-- Prove2me | solution 2 for CalibMechDesign.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:48:21.115321+00:00
-- url     : https://prove2.me/submissions/8b0d875d-8c9d-4b60-ad1a-46cc8ae71c65

import Theorems.hex_7d.hex_22.Thm_CalibMechDesign_truthfulPayoffBound
import Theorems.hex_f6.hex_6b.Thm_CalibMechDesign_convexDynamicOutcomes
import Theorems.hex_95.hex_11.Thm_CalibMechDesign_liftAtPrior
import Theorems.hex_91.hex_f1.Thm_CalibMechDesign_proposition_C_1
import Theorems.hex_99.hex_79.Thm_CalibMechDesign_finiteDynamicRevelation
import Theorems.hex_f1.hex_03.Thm_CalibMechDesign_finiteDynamicSplit
import Theorems.hex_dd.hex_1e.Thm_IsCompact_convexHull
open CalibMechDesign MeasureTheory ProbabilityTheory Finset Filter Topology

private theorem dynamicHull {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) :
    TwoStageImplementableWith p (fun _ => f)
      (fun μ r => LacksPUD f (payoffAt u μ.val) r ∧ ExAnteIR f (payoffAt u μ.val) a0 r) v ↔
    (p,v) ∈ convexHull ℝ {z : (Ω → ℝ) × (A → Θ → Ω → ℝ) |
      ∃ (μ : Belief Ω) (r : Θ → Belief A), LacksPUD f (payoffAt u μ.val) (fun t => (r t).val) ∧
        ExAnteIR f (payoffAt u μ.val) a0 (fun t => (r t).val) ∧
        z = (μ.val,fun a t ω => μ.val ω * f t * (r t).val a)} := by
  classical
  let F (μ : Belief Ω) (r : Θ → Belief A) : ((Ω → ℝ) × (A → Θ → Ω → ℝ)) := (μ.val,fun a t ω => μ.val ω * f t * (r t).val a)
  let K : Set ((Ω → ℝ) × (A → Θ → Ω → ℝ)) := {z | ∃ (μ : Belief Ω) (r : Θ → Belief A), LacksPUD f (payoffAt u μ.val) (fun t => (r t).val) ∧
        ExAnteIR f (payoffAt u μ.val) a0 (fun t => (r t).val) ∧ z = F μ r}
  rw [finiteDynamicSplit p hp f u a0 v]
  constructor
  · rintro ⟨n,w,μ,r,hw,hr,hp',hv⟩
    have he : (p,v) = ∑ j, w j • F (μ j) (r j) := by
      apply Prod.ext
      · funext ω; simpa [F,Prod.fst_sum] using (hp' ω).symm
      · funext a t ω
        change v a t ω = _
        rw [hv]; simp only [F,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
        apply sum_congr rfl; intro j _; ring
    rw [he]; apply (convex_convexHull ℝ K).sum_mem (fun j _ => hw.1 j) hw.2
    intro j _; exact subset_convexHull ℝ K ⟨μ j,r j,(hr j).1,(hr j).2,rfl⟩
  · intro h
    obtain ⟨I,hI,y,w,hy,_,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull h
    have hrep (i : I) := hy (Set.mem_range_self i)
    choose μ r h1 h2 h3 using hrep
    let e := Fintype.equivFin I
    refine ⟨_,w ∘ e.symm,μ ∘ e.symm,r ∘ e.symm,⟨fun j => (hw _).le,(e.symm.sum_comp w).trans hs⟩,
      fun j => ⟨h1 _,h2 _⟩,?_,?_⟩
    · intro ω
      simp only [Function.comp_apply]; rw [e.symm.sum_comp (fun j => w j * (μ j).val ω)]
      simpa [h3,Prod.fst_sum] using congrArg (fun z : ((Ω → ℝ) × (A → Θ → Ω → ℝ)) => z.1 ω) he
    · intro a t ω
      simp only [Function.comp_apply]; rw [e.symm.sum_comp (fun j => w j * ((μ j).val ω * (r j t).val a))]
      have h := congrArg (fun z : ((Ω → ℝ) × (A → Θ → Ω → ℝ)) => z.2 a t ω) he
      simp [h3,Prod.snd_sum] at h; rw [← h,mul_sum]
      apply sum_congr rfl; intro j _; ring

private theorem dynamicTruth {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) :
    (∃ φ : DynMech Ω Θ A, DynImplements (priorMeasure p) f u a0 φ v) ↔
    ∃ φ : DynMech Ω Θ A, φ.IsMarkov ∧ IsFullParticipation a0 φ ∧
      IsBestResponse (priorMeasure p) f a0 u φ truthful ∧
      ∀ a t ω, Tendsto (fun T => occupation (priorMeasure p) f a0 φ truthful T a t ω) atTop (𝓝 (v a t ω)) := by
  classical
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  constructor
  · rintro ⟨φ,hφ,st,hbr,hl⟩
    have : IsProbabilityMeasure (priorMeasure p) := by
      constructor; simp [priorMeasure,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun s _ => hp.1 s),hp.2]
    have hn : Nonempty Θ := by by_contra! h; letI : IsEmpty Θ := h; simpa using hf.2
    obtain ⟨ψ,hψ,hpart,hbr',he⟩ := finiteDynamicRevelation (priorMeasure p) f hf u a0 (Classical.choice hn) φ hφ st hbr
    refine ⟨ψ,hψ,hpart,hbr',fun a t ω => (hl a t ω).congr (fun T => ?_)⟩
    unfold occupation
    congr 1; apply sum_congr rfl; intro i _
    let B : Set (Ω × (Fin T → Θ × A)) := {x | x.1 = ω ∧ (x.2 i).1 = t ∧ (x.2 i).2 = a}
    have h := congrArg (fun (μ : Measure (Ω × (Fin T → Θ × A))) => μ B) (he T)
    simp only [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at h
    exact congrArg ENNReal.toReal h
  · rintro ⟨φ,hφ,_,hbr,hl⟩; exact ⟨φ,hφ,truthful,hbr,hl⟩

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) :
    (∃ φ : DynMech Ω Θ A, DynImplements (priorMeasure p) f u a0 φ v) ↔
    TwoStageImplementableWith p (fun _ => f)
      (fun μ r => LacksPUD f (payoffAt u μ.val) r ∧ ExAnteIR f (payoffAt u μ.val) a0 r) v := by
  classical
  let K : Set (Belief Ω × (Θ → Belief A)) := {x | LacksPUD f (payoffAt u x.1.val) (fun t => (x.2 t).val) ∧
        ExAnteIR f (payoffAt u x.1.val) a0 (fun t => (x.2 t).val)}
  let F (x : Belief Ω × (Θ → Belief A)) : (Ω → ℝ) × (A → Θ → Ω → ℝ) :=
    (x.1.val,fun a t ω => x.1.val ω * f t * (x.2 t).val a)
  have hC : IsCompact (F '' K) := by
    have h1 (ω : Ω) : Continuous (fun z : Belief Ω × (Θ → Belief A) => z.1.val ω) :=
      (continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)
    have h2 (t : Θ) (a : A) : Continuous (fun z : Belief Ω × (Θ → Belief A) => (z.2 t).val a) :=
      (continuous_apply a).comp (continuous_subtype_val.comp ((continuous_apply t).comp continuous_snd))
    have hc : IsClosed K := by
      unfold K LacksPUD ExAnteIR payoffAt
      simp only [Set.setOf_and,Set.setOf_forall]
      apply IsClosed.inter
      · apply isClosed_iInter; intro σ; apply isClosed_iInter; intro _
        exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
    apply hc.isCompact.image
    unfold F; exact (continuous_subtype_val.comp continuous_fst).prodMk (by fun_prop)
  have he : F '' K = {z : (Ω → ℝ) × (A → Θ → Ω → ℝ) |
      ∃ (μ : Belief Ω) (r : Θ → Belief A), LacksPUD f (payoffAt u μ.val) (fun t => (r t).val) ∧
        ExAnteIR f (payoffAt u μ.val) a0 (fun t => (r t).val) ∧ z = (μ.val,fun a t ω => μ.val ω * f t * (r t).val a)} := by
    ext z; constructor
    · rintro ⟨⟨μ,r⟩,h,rfl⟩; exact ⟨μ,r,h.1,h.2,rfl⟩
    · rintro ⟨μ,r,h,h',rfl⟩; exact ⟨(μ,r),⟨h,h'⟩,rfl⟩
  rw [dynamicHull p hp f u a0 v,← he]
  constructor
  · intro h; obtain ⟨φ,hφ,hpart,hbr,hv⟩ := (dynamicTruth p hp f hf u a0 v).mp h
    by_contra hn
    obtain ⟨L,b,hb,hgt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (F '' K)) hC.convexHull.isClosed hn
    obtain ⟨μ,r,hdev,hir,hL⟩ := truthfulPayoffBound p hp f hf u a0 v φ hφ hpart hbr hv L
    have hx : F (μ,r) ∈ convexHull ℝ (F '' K) := subset_convexHull _ _ ⟨(μ,r),⟨hdev,hir⟩,rfl⟩
    exact (not_lt_of_ge hL) ((hb _ hx).trans hgt)
  · intro h
    apply (convexHull_min _ (convexDynamicOutcomes f hf u a0) h).2
    rintro z ⟨⟨μ,r⟩,hr,rfl⟩
    refine ⟨μ.property,?_⟩
    have hb := proposition_C_1 f hf (payoffAt u μ.val) a0 (fun t => (r t).val) (fun t => (r t).property) hr.1 hr.2
    have hl := liftAtPrior μ.val μ.property f hf u a0 (fun a t => f t * (r t).val a) hb
    simpa only [F,mul_assoc] using hl
