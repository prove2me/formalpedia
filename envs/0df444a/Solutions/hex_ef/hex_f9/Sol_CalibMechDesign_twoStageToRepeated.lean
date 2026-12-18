-- Prove2me | solution 1 for CalibMechDesign.twoStageToRepeated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:34:32.447499+00:00
-- url     : https://prove2.me/submissions/75757928-980d-4d8f-adfb-b66606d49834

import Theorems.hex_d4.hex_62.Thm_CalibMechDesign_realizeFiniteDisclosure
import Theorems.hex_54.hex_20.Thm_CalibMechDesign_repeatedOccupationFactor
import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private theorem stepProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
  classical
  have : IsMarkovKernel (φ.κ t) := hφ t
  have : IsMarkovKernel (st.σ t) := (hs t).2.2
  constructor
  unfold stepLaw
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
    Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
    measure_univ,lintegral_one,mul_one]
  convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
  all_goals try simp
  apply sum_congr rfl; intro θ _
  rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
  simp

private theorem playPrefix {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) :
    (playLaw ρ f a0 φ st (t+1)).map (fun x => (x.1, Fin.init x.2)) = playLaw ρ f a0 φ st t := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have hstep := stepProb f hf a0 φ hφ st hs t
  ext B hB
  rw [Measure.map_apply Measurable.of_discrete hB,playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ x, B.indicator 1 x ∂playLaw ρ f a0 φ st t := by
      apply lintegral_congr
      intro x
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      by_cases hx : x ∈ B
      · have e : (fun r : Rec Θ M A => (x.1, Fin.snoc x.2 r)) ⁻¹' ((fun y : S × (Fin (t+1) → Rec Θ M A) => (y.1, Fin.init y.2)) ⁻¹' B) = Set.univ := by
          ext r; simp [hx]
        rw [e,measure_univ,Set.indicator_of_mem hx]; rfl
      · have e : (fun r : Rec Θ M A => (x.1, Fin.snoc x.2 r)) ⁻¹' ((fun y : S × (Fin (t+1) → Rec Θ M A) => (y.1, Fin.init y.2)) ⁻¹' B) = ∅ := by
          ext r; simp [hx]
        rw [e,measure_empty,Set.indicator_of_notMem hx]
    _ = _ := by simp [lintegral_indicator hB]

private theorem recordMass {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) (i : Fin T) (s : S) (r : Rec Θ M A) :
    playLaw ρ f a0 φ st T {x | x.1 = s ∧ x.2 i = r} =
      ∑ h : (Fin i.val → Rec Θ M A), playLaw ρ f a0 φ st i.val {(s,h)} * stepLaw f a0 φ st i.val (s,h) {r} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction T with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,Fintype.sum_prod_type]
      rw [sum_eq_single s]
      · apply sum_congr rfl; intro h _
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,mul_comm]
        congr 2
        ext x; simp
      · intro b _ hb
        apply sum_eq_zero; intro h _
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        have he : (fun x : Rec Θ M A => (b, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h x)) ⁻¹' {y | y.1 = s ∧ y.2 (Fin.last t) = r} = ∅ := by ext; simp [hb]
        simp [he]
      · simp
    · have hp := congrArg (fun (m : Measure (S × (Fin t → Rec Θ M A))) => m {x | x.1 = s ∧ x.2 j = r})
          (playPrefix ρ f hf a0 φ hφ st hs t)
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hp
      exact hp.trans (ih j)


private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]

private theorem msgMarg {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : IsRepStrategy st)
    (T : ℕ) (s : S) (θ : Θ) (a : A) :
    occupation ρ f a0 φ st T a θ s = ∑ m, occupationMsg ρ f a0 φ st T a θ m s := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st T
  have : IsProbabilityMeasure P := playProb _ _ hf _ _ hφ _ hs.1 T
  have hnone (t : Fin T) : P {x | x.1 = s ∧ x.2 t = (θ,Sum.inr (),a)} = 0 := by
    rw [show P = _ from rfl,recordMass ρ f hf a0 φ hφ st hs.1 T t s (θ,Sum.inr (),a)]
    apply sum_eq_zero; intro h _
    suffices stepLaw f a0 φ st t (s,h) {(θ,Sum.inr (),a)} = 0 by simp [this]
    unfold stepLaw
    simp only [hs.2,sub_self,ENNReal.ofReal_zero,ENNReal.ofReal_one,one_smul,zero_smul,add_zero,
      Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    apply sum_eq_zero; intro θ' _
    suffices (∀ m : M, (fun b : A => (θ',Sum.inl m,b)) ⁻¹' {(θ,(Sum.inr () : M ⊕ Unit),a)} = ∅) by simp [this]
    intro m; ext x; simp
  have eq (t : Fin T) : (P {x | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a}).toReal =
      ∑ m : M, (P {x | x.1 = s ∧ x.2 t = (θ,Sum.inl m,a)}).toReal := by
    let B (m : M ⊕ Unit) := {x : S × (Fin T → Rec Θ M A) | x.1 = s ∧ x.2 t = (θ,m,a)}
    have hu : {x : S × (Fin T → Rec Θ M A) | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a} = ⋃ m, B m := by
      ext x; simp [B,Prod.ext_iff]
    have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro x ⟨_,hi⟩ ⟨_,hj⟩
      exact hij (congrArg (fun r : Rec Θ M A => r.2.1) (hi.symm.trans hj))
    rw [hu,measure_iUnion hd (fun _ => MeasurableSet.of_discrete),tsum_fintype,
      ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),Fintype.sum_sum_type]
    simp [B,hnone]
  unfold occupation occupationMsg
  change _ * ∑ t, (P _).toReal = _
  simp_rw [eq,← mul_sum]
  rw [sum_comm]

private theorem labelPayoff {Ω E K Θ A M : Type*} [Fintype Ω] [Fintype E] [Fintype K] [Fintype Θ]
    [Fintype A] [Fintype M] [DecidableEq K] [DecidableEq M]
    (p : Ω → ℝ) (η : E → ℝ) (f : Θ → ℝ) (w : K → ℝ) (μ : K → Belief Ω)
    (π : Ω → E → K) (u : A → Θ → Ω → ℝ) (g : K → M → A → ℝ)
    (b : (Ω × E) → Θ → M → ℝ) (hb : ∀ s θ, b s θ ∈ stdSimplex ℝ M)
    (heq : ∀ s s' : Ω × E, π s.1 s.2 = π s'.1 s'.2 → b s = b s')
    (hbayes : ∀ ω k, p ω * (∑ e, if π ω e = k then η e else 0) = w k * (μ k).val ω)
    (msg : Θ → M) (hf : ∀ θ, 0 ≤ f θ) (hw : ∀ k, 0 ≤ w k)
    (hic : ∀ k θ m, ∑ a, g k m a * payoffAt u (μ k).val a θ ≤ ∑ a, g k (msg θ) a * payoffAt u (μ k).val a θ) :
    ((∑ s : Ω × E, ∑ θ, ∑ a, (∑ m, (p s.1 * η s.2 * f θ * b s θ m * g (π s.1 s.2) m a)) * u a θ s.1) ≤ ∑ k, w k * ∑ θ, f θ * ∑ a, g k (msg θ) a * payoffAt u (μ k).val a θ) ∧
    ((∀ s θ m, b s θ m = if m = msg θ then 1 else 0) →
      (∑ s : Ω × E, ∑ θ, ∑ a, (∑ m, (p s.1 * η s.2 * f θ * b s θ m * g (π s.1 s.2) m a)) * u a θ s.1) = ∑ k, w k * ∑ θ, f θ * ∑ a, g k (msg θ) a * payoffAt u (μ k).val a θ) := by
  classical
  let B (k : K) (θ : Θ) (m : M) := if h : ∃ s : Ω × E, π s.1 s.2 = k then b h.choose θ m else if m = msg θ then 1 else 0
  have hB (s : Ω × E) : B (π s.1 s.2) = b s := by
    have h : ∃ z : Ω × E, π z.1 z.2 = π s.1 s.2 := ⟨s,rfl⟩
    funext θ m; simp only [B,dif_pos h,heq h.choose s h.choose_spec]
  have hsimple (k θ) : B k θ ∈ stdSimplex ℝ M := by
    by_cases h : ∃ s : Ω × E, π s.1 s.2 = k
    · simpa only [B,dif_pos h] using hb h.choose θ
    · simp only [B,dif_neg h]; exact ⟨fun m => by positivity, by simp⟩
  let V (k : K) (ω : Ω) := ∑ θ, f θ * ∑ m, B k θ m * ∑ a, g k m a * u a θ ω
  have hsplit (ω) :
      ∑ e, p ω * η e * V (π ω e) ω = ∑ k, w k * (μ k).val ω * V k ω := by
    simp_rw [← hbayes, mul_right_comm (p ω) _ (V _ ω),mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    simp [mul_ite]
  have he : (∑ s : Ω × E, ∑ θ, ∑ a, (∑ m, (p s.1 * η s.2 * f θ * b s θ m * g (π s.1 s.2) m a)) * u a θ s.1) = ∑ k, w k * ∑ θ, f θ * ∑ m, B k θ m * ∑ a, g k m a * payoffAt u (μ k).val a θ := by
    calc
      _ = ∑ ω, ∑ e, p ω * η e * V (π ω e) ω := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl; intro ω _
        apply sum_congr rfl; intro e _
        simp only [V,show B (π ω e) = b (ω,e) from hB (ω,e),mul_sum,sum_mul]
        apply sum_congr rfl; intro θ _
        rw [sum_comm]
        apply sum_congr rfl; intro m _
        apply sum_congr rfl; intro a _
        ring
      _ = ∑ k, w k * ∑ θ, f θ * ∑ m, B k θ m * ∑ a, g k m a * payoffAt u (μ k).val a θ := by
        simp_rw [hsplit]; rw [sum_comm]
        apply sum_congr rfl; intro k _
        simp only [V,payoffAt,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro θ _
        rw [sum_comm]
        apply sum_congr rfl; intro m _
        rw [sum_comm]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro ω _
        ring
  rw [he]
  constructor
  ·
      apply sum_le_sum; intro k _
      apply mul_le_mul_of_nonneg_left _ (hw k)
      apply sum_le_sum; intro θ _
      apply mul_le_mul_of_nonneg_left _ (hf θ)
      calc
        _ ≤ ∑ m, B k θ m * ∑ a, g k (msg θ) a * payoffAt u (μ k).val a θ := by
          apply sum_le_sum; intro m _
          exact mul_le_mul_of_nonneg_left (hic _ _ _) ((hsimple k θ).1 _)
        _ = _ := by rw [← sum_mul,(hsimple k θ).2,one_mul]
  · intro h
    have hB' (k θ m) : B k θ m = if m = msg θ then 1 else 0 := by unfold B; split_ifs <;> simp_all
    simp [hB',ite_mul]

private theorem repMarkov {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A) : (repeatedAsDyn φ).IsMarkov := by
  intro t; constructor; intro x
  constructor
  change (∑ a, ENNReal.ofReal (φ x.2.2 x.1 a) • Measure.dirac a) Set.univ = 1
  simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hφ x.2.2 x.1).1 a),(hφ x.2.2 x.1).2]


open Filter Topology

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ)
    (hv : TwoStageImplementableWith p (fun _ => f)
      (fun μ r => ICBelief u μ.val r ∧ IRBelief u a0 μ.val r) v) : RepImplementable p f u a0 v := by
  classical
  have hclosed : IsClosed {z : Belief Ω × (Θ → Belief A) |
      ICBelief u z.1.val (fun t => (z.2 t).val) ∧ IRBelief u a0 z.1.val (fun t => (z.2 t).val)} := by
    have h1 (ω : Ω) : Continuous (fun z : Belief Ω × (Θ → Belief A) => z.1.val ω) :=
      (continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)
    have h2 (t : Θ) (a : A) : Continuous (fun z : Belief Ω × (Θ → Belief A) => (z.2 t).val a) :=
      (continuous_apply a).comp (continuous_subtype_val.comp ((continuous_apply t).comp continuous_snd))
    unfold ICBelief IRBelief payoffAt
    simp only [Set.setOf_and,Set.setOf_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun t => isClosed_iInter fun b => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨n,l,η,π,w,μ,r,hη,hw,hr,hj,ho⟩ := realizeFiniteDisclosure p hp _ _ hclosed v hv
  let e := Fintype.equivFin (Option Θ)
  let msg (θ : Θ) := e (some θ)
  let g (j : Fin n) (m : Fin (Fintype.card (Option Θ))) (a : A) :=
    (e.symm m).elim (if a = a0 then 1 else 0) (fun t => (r j t).val a)
  let φ (m : Fin (Fintype.card (Option Θ))) (s : Ω × Fin l) := g (π s.1 s.2) m
  have hg (j) (m) : g j m ∈ stdSimplex ℝ A := by
    cases hm : e.symm m with
    | none => exact ⟨fun a => by simp [g,hm]; positivity, by simp [g,hm]⟩
    | some t => simpa [g,hm] using (r j t).property
  have hic (j t m) : (∑ a, g j m a * payoffAt u (μ j).val a t) ≤
      ∑ a, g j (msg t) a * payoffAt u (μ j).val a t := by
    cases hm : e.symm m with
    | none => simpa [g,hm,msg,ite_mul] using (hr j).2 t
    | some b => simpa [g,hm,msg] using (hr j).1 t b
  have : DiscreteMeasurableSpace (Fin (Fintype.card (Option Θ)) ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let σ : AgentStrategy Θ (Fin (Fintype.card (Option Θ))) A :=
    ⟨fun _ _ => 1,fun _ => Kernel.deterministic (fun x => msg x.2) Measurable.of_discrete⟩
  have hs : IsRepStrategy σ := ⟨fun _ => ⟨measurable_const,fun _ => by simp [σ],by dsimp [σ]; infer_instance⟩, fun _ _ => rfl⟩
  let ρ := priorTilde p η
  have hmass (s : Ω × Fin l) : ρ {s} = ENNReal.ofReal (p s.1 * η s.2) := by
    simp [ρ,priorTilde,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite]
  have : IsProbabilityMeasure ρ := by
    constructor
    simp [ρ,priorTilde,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun (i : Ω × Fin l) _ => mul_nonneg (hp.1 i.1) (hη.1 i.2)),
      Fintype.sum_prod_type,← mul_sum,hη.2,hp.2]
    simp_rw [ENNReal.ofReal_mul (hp.1 _),← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun j _ => hη.1 j),hη.2,ENNReal.ofReal_one,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp.1 j),hp.2,ENNReal.ofReal_one]
  have hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A := fun m s => hg _ _
  have hmark := repMarkov φ hφ
  let U := ∑ j, w j * ∑ θ, f θ * ∑ a, g j (msg θ) a * payoffAt u (μ j).val a θ
  let ν (a : A) (θ : Θ) (m : Fin (Fintype.card (Option Θ))) (s : Ω × Fin l) :=
    p s.1 * η s.2 * f θ * (if m = msg θ then 1 else 0) * φ m s a
  have hfinite (st : AgentStrategy Θ (Fin (Fintype.card (Option Θ))) A) (hst : IsRepStrategy st)
      (T : ℕ) (hT : 0 < T) :
      avgPayoff ρ f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ) st T ≤ U ∧
      (st = σ → avgPayoff ρ f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ) st T = U ∧
      ∀ a θ m s, occupationMsg ρ f a0 (repeatedAsDyn φ) st T a θ m s = ν a θ m s) := by
    obtain ⟨b,hb,hbe,hconst,hocc⟩ := repeatedOccupationFactor ρ f hf a0 φ hφ st hst T hT
    simp only [hmass,fun s : Ω × Fin l => ENNReal.toReal_ofReal (mul_nonneg (hp.1 s.1) (hη.1 s.2))] at hocc
    have hval := labelPayoff p η f w μ π u g b hb (fun s s' h => hbe _ _ (fun m => by simp [φ,h])) hj msg hf.1 hw.1 hic
    have hpay := payoffOccupationIdentity ρ f hf a0 (fun a θ s => u a θ s.1) _ hmark st hst.1 T
    simp_rw [msgMarg ρ f hf a0 _ hmark st hst T,hocc] at hpay
    refine ⟨hpay.trans_le hval.1,?_⟩
    rintro rfl
    have hbt (s θ m) : b s θ m = if m = msg θ then 1 else 0 := by
      apply hconst
      intro t h
      by_cases he : m = msg θ
      · simp [σ,Kernel.deterministic_apply,he]
      · simp [σ,Kernel.deterministic_apply,he,Ne.symm he,Measure.dirac_apply' _ MeasurableSet.of_discrete]
    exact ⟨hpay.trans (hval.2 hbt),fun a θ m s => by rw [hocc,hbt]⟩
  refine ⟨_,l,η,e none,φ,σ,ν,⟨hη,hφ,by simp [φ,g]⟩,⟨hs,?_⟩,?_,?_⟩
  · intro st hst
    have hlarge : ∀ᶠ T : ℕ in atTop, 0 < T := eventually_gt_atTop 0
    have htruth : (fun T => avgPayoff ρ f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ) σ T) =ᶠ[atTop] fun _ => U :=
      hlarge.mono fun T ht => ((hfinite σ hs T ht).2 rfl).1
    rw [liminf_congr htruth,liminf_const]
    apply limsup_le_of_le _ (hlarge.mono fun T ht => (hfinite st hst T ht).1)
    obtain ⟨L,hL⟩ := (Set.finite_range (fun y : A × Θ × Ω => u y.1 y.2.1 y.2.2)).bddBelow
    apply isCoboundedUnder_le_of_eventually_le atTop (x := L)
    filter_upwards [hlarge] with T hT
    have hprob := playProb ρ f hf a0 _ hmark st hst.1 T
    unfold avgPayoff
    have lower (x : (Ω × Fin l) × (Fin T → Rec Θ (Fin (Fintype.card (Option Θ))) A)) :
        L ≤ 1 / (T : ℝ) * ∑ t, u (x.2 t).2.2 (x.2 t).1 x.1.1 := by
      calc
        L = 1 / (T : ℝ) * ∑ _t : Fin T, L := by simp [Nat.ne_of_gt hT]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum; intro t _
          exact hL ⟨((x.2 t).2.2,(x.2 t).1,x.1.1),rfl⟩
    simpa using integral_mono (μ := playLaw ρ f a0 (repeatedAsDyn φ) st T) (integrable_const L) Integrable.of_finite lower
  · intro a θ m s
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with T ht using (((hfinite σ hs T ht).2 rfl).2 a θ m s).symm
  · intro a θ ω
    rw [ho]
    simp [ν,φ,g,msg,ite_mul,mul_ite,mul_sum,mul_assoc]
    apply sum_congr rfl; intro e _; ring
