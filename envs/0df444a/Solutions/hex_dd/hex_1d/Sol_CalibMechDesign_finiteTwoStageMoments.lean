-- Prove2me | solution 1 for CalibMechDesign.finiteTwoStageMoments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:15:56.574093+00:00
-- url     : https://prove2.me/submissions/309dc901-6a68-4009-b4d9-0ad909373984

import Theorems.hex_dd.hex_1e.Thm_IsCompact_convexHull
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

open MeasureTheory CalibMechDesign Finset Set
open scoped ENNReal

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Ω → Θ → ℝ)
    (C : Belief Ω → (Θ → A → ℝ) → Prop)
    (hC : IsClosed {z : Belief Ω × (Θ → Belief A) | C z.1 (fun t => (z.2 t).val)})
    (v : A → Θ → Ω → ℝ) (hv : TwoStageImplementableWith p f C v) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (m : Fin n → Belief Ω) (r : Fin n → Θ → Belief A),
      w ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, C (m j) (fun t => (r j t).val)) ∧
      (∀ ω, ∑ j, w j * (m j).val ω = p ω) ∧
      ∀ a t ω, v a t ω = f ω t * ∑ j, w j * ((m j).val ω * (r j t).val a) := by
  classical
  obtain ⟨β,α,hβ,hbp,ha,hCα,rfl⟩ := hv
  let τ := beliefDist p β
  have hprob (ω) : IsProbabilityMeasure (β ω) := hβ ω
  have : IsProbabilityMeasure τ := by
    constructor
    simp [τ,beliefDist, Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i),hp.2]
  let B := Belief Ω × (Θ → Belief A)
  let E := Ω → Option (Θ × A) → ℝ
  let K : Set B := {z | C z.1 (fun t => (z.2 t).val)}
  let F (z : B) : E := fun ω j => match j with
    | none => z.1.val ω
    | some (t,a) => z.1.val ω * (z.2 t).val a
  have hF : Continuous F := by
    apply continuous_pi; intro ω
    apply continuous_pi; intro j
    cases j with
    | none => exact (continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)
    | some j =>
      change Continuous (fun x : Belief Ω × (Θ → Belief A) => x.1.val ω * (x.2 j.1).val j.2)
      exact ((continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply j.2).comp (continuous_subtype_val.comp ((continuous_apply j.1).comp continuous_snd)))
  have hK : IsCompact K := hC.isCompact
  let z (μ : Belief Ω) : B := (μ,fun t => ⟨α t μ,ha.1 t μ⟩)
  have hz : Measurable z := measurable_id.prodMk (measurable_pi_lambda _ fun t =>
    (measurable_pi_lambda _ fun a => ha.2 t a).subtype_mk)
  have hbound (ω : Ω) (j : Option (Θ × A)) (x : B) : F x ω j ∈ Set.Icc (0:ℝ) 1 := by
    have h1 := stdSimplex_subset_Icc ℝ x.1.property
    cases j with
    | none => exact ⟨h1.1 ω,h1.2 ω⟩
    | some j =>
      have h2 := stdSimplex_subset_Icc ℝ (x.2 j.1).property
      exact ⟨mul_nonneg (h1.1 ω) (h2.1 _),mul_le_one₀ (h1.2 ω) (h2.1 _) (h2.2 _)⟩
  have hfi : Integrable (fun μ => F (z μ)) τ := by
    apply Integrable.of_eval; intro ω
    apply Integrable.of_eval; intro j
    apply Integrable.of_bound (((measurable_pi_apply j).comp ((measurable_pi_apply ω).comp
      (hF.measurable.comp hz))).aestronglyMeasurable) 1
    filter_upwards with μ
    exact (Real.norm_of_nonneg (hbound ω j (z μ)).1).le.trans (hbound ω j (z μ)).2
  have hmem : (∫ μ, F (z μ) ∂τ) ∈ convexHull ℝ (F '' K) := by
    apply (convex_convexHull _ _).integral_mem ((hK.image hF).convexHull.isClosed) _ hfi
    filter_upwards [Measure.support_mem_ae (μ := τ)] with μ hμ
    exact subset_convexHull _ _ ⟨z μ,hCα _ hμ,rfl⟩
  obtain ⟨I,hI,y,w,hy,_,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hrep (i : I) := hy (Set.mem_range_self i)
  choose x hx hxy using hrep
  let e := Fintype.equivFin I
  refine ⟨_,w ∘ e.symm,fun j => (x (e.symm j)).1,fun j => (x (e.symm j)).2,
    ⟨fun j => (hw _).le,(e.symm.sum_comp w).trans hs⟩,fun j => hx _,?_,?_⟩
  all_goals
    have heval (ω) (j) : ∑ i, w i * F (x i) ω j = ∫ μ, F (z μ) ω j ∂τ := by
      simp_rw [hxy]
      have h := congrArg (fun (b : E) => b ω j) he
      dsimp [E] at h
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_integral hfi.eval,eval_integral (hfi.eval ω).eval] using h
    have weighted (ω) (g : Belief Ω → ℝ) : p ω * ∫ μ, g μ ∂β ω = ∫ μ, μ.val ω * g μ ∂τ := by
      have eq : ENNReal.ofReal (p ω) • β ω = τ.withDensity (fun μ => ENNReal.ofReal (μ.val ω)) := by
        ext s hs; rw [withDensity_apply _ hs]; exact hbp ω s hs
      have e1 := congrArg (fun ν => ∫ μ, g μ ∂ν) eq
      rw [integral_withDensity_eq_integral_toReal_smul (f := fun μ : Belief Ω => ENNReal.ofReal (μ.val ω))
        (ENNReal.measurable_ofReal.comp ((measurable_pi_apply ω).comp measurable_subtype_coe))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g] at e1
      simpa [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (hp.1 _),
        fun x : Belief Ω => ENNReal.toReal_ofReal (x.property.1 ω)] using e1
  · intro ω
    simp only [Function.comp_apply]
    rw [e.symm.sum_comp (fun i => w i * (x i).1.val ω)]
    exact (heval ω none).trans (by simpa [F,z] using (weighted ω (fun _ => 1)).symm)
  · intro a t ω
    simp only [Function.comp_apply]
    rw [e.symm.sum_comp (fun i => w i * ((x i).1.val ω * ((x i).2 t).val a))]
    rw [heval ω (some (t,a))]
    change p ω * f ω t * _ = f ω t * (∫ μ, μ.val ω * α t μ a ∂τ)
    rw [← weighted]; ring
