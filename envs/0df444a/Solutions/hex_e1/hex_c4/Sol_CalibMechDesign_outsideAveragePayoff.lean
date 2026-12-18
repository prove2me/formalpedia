-- Prove2me | solution 1 for CalibMechDesign.outsideAveragePayoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:07:03.697698+00:00
-- url     : https://prove2.me/submissions/cbce560a-93f9-4ef5-b26c-e1ca2d057045

import Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix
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

private theorem stagePayoff {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → S → ℝ) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid) (T : ℕ) :
    avgPayoff ρ f a0 u φ st T = (1 / (T:ℝ)) * ∑ i : Fin T,
      ∫ x, ∑ r : Rec Θ M A, (stepLaw f a0 φ st i x {r}).toReal * u r.2.2 r.1 x.1 ∂playLaw ρ f a0 φ st i := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st
  have hP (n) : IsProbabilityMeasure (P n) := playProb ρ f hf a0 φ hφ st hs n
  have hstep (n x) : IsProbabilityMeasure (stepLaw f a0 φ st n x) := stepProb f hf a0 φ hφ st hs n x
  unfold avgPayoff
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => Integrable.of_finite (μ := P T))]
  congr 1; apply sum_congr rfl; intro i _
  let pick (x : S × (Fin T → Rec Θ M A)) := (x.1,x.2 i)
  let V (y : S × Rec Θ M A) := u y.2.2.2 y.2.1 y.1
  change (∫ x, V (pick x) ∂P T) = ∫ x, _ ∂P i.val
  rw [← integral_map (Measurable.of_discrete (f := pick)).aemeasurable (Measurable.of_discrete (f := V)).aestronglyMeasurable]
  rw [integral_fintype (Integrable.of_finite (f := V)),integral_fintype (Integrable.of_finite (μ := P i.val))]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [measureReal_def,smul_eq_mul,Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  apply sum_congr rfl; intro s _
  have hz (r : Rec Θ M A) : pick ⁻¹' {(s,r)} = {x | x.1 = s ∧ x.2 i = r} := by ext; simp [pick]
  have hreal (r : Rec Θ M A) : (P T {x | x.1 = s ∧ x.2 i = r}).toReal =
      ∑ h : Fin i.val → Rec Θ M A, (P i.val {(s,h)}).toReal * (stepLaw f a0 φ st i (s,h) {r}).toReal := by
    rw [show P T {x | x.1 = s ∧ x.2 i = r} = _ from recordMass ρ f hf a0 φ hφ st hs T i s r,
      ENNReal.toReal_sum (fun h _ => ENNReal.mul_ne_top (measure_ne_top (P i.val) _) (measure_ne_top (stepLaw f a0 φ st i (s,h)) _))]
    simp only [ENNReal.toReal_mul,P]
  simp_rw [hz,hreal]
  simp only [ENNReal.toReal_mul,sum_mul,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro h _
  apply sum_congr rfl; intro r _; simp [V,P,mul_assoc]

private theorem playTake {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (n t : ℕ) (ht : n ≤ t) :
    (playLaw ρ f a0 φ st t).map (fun x => (x.1,fun i : Fin n => x.2 (i.castLE ht))) = playLaw ρ f a0 φ st n := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction t,ht using Nat.le_induction with
  | base => simpa using Measure.map_id (μ := playLaw ρ f a0 φ st n)
  | succ t h ih =>
    rw [← ih,← playLawPrefix ρ f hf a0 φ hφ st hs t,Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl

private theorem stepType {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (θ : Θ) :
    stepLaw f a0 φ st t (s,h) {r | r.1 = θ} = ENNReal.ofReal (f θ) := by
  classical
  have : IsMarkovKernel (φ.κ t) := hφ t
  have : IsMarkovKernel (st.σ t) := (hs t).2.2
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply]
  have he (j : Θ) (m : M) : (fun a : A => (j, Sum.inl m, a)) ⁻¹' {r : Rec Θ M A | r.1 = θ} =
      if j = θ then Set.univ else ∅ := by by_cases h : j = θ <;> ext <;> simp [h]
  simp only [he]; rw [sum_eq_single θ]
  · simp only [ite_true,measure_univ,lintegral_one,mul_one,if_pos rfl]
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]; simp
  · intro j _ hj; simp [hj]
  · simp

private theorem stepPoint {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (θ : Θ) (m : M ⊕ Unit) (a : A) :
    stepLaw f a0 φ st t (s,h) {(θ,m,a)} = ENNReal.ofReal (f θ) *
      m.elim (fun j => ENNReal.ofReal (st.p t (h,θ)) * ((st.σ t (h,θ)) {j} * φ.κ t (s,pubHist h,j) {a}))
        (fun _ => if a = a0 then ENNReal.ofReal (1-st.p t (h,θ)) else 0) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply, Set.mem_singleton_iff,Prod.mk.injEq,Pi.one_apply]
  have he (j : Θ) (b : M) : (fun v : A => (j,Sum.inl b,v)) ⁻¹' {(θ,m,a)} =
      if j = θ ∧ Sum.inl b = m then {a} else ∅ := by
    by_cases h : j = θ ∧ Sum.inl b = m
    · rw [if_pos h]; ext v; simp [h.1,h.2]
    · rw [if_neg h]; apply Set.eq_empty_iff_forall_notMem.mpr; intro v hv
      change (j,Sum.inl b,v) = (θ,m,a) at hv
      exact h ⟨congrArg Prod.fst hv,congrArg (fun x : Rec Θ M A => x.2.1) hv⟩
  simp_rw [he]
  rw [sum_eq_single θ]
  · simp only [true_and,eq_self_iff_true]
    cases m with
    | inl m =>
      simp only [Sum.inl.injEq,Sum.inr_ne_inl,false_and,if_false,mul_zero,add_zero,Sum.elim_inl]
      rw [sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · simp
    | inr j =>
      cases j
      simp only [Sum.inl_ne_inr,if_false,measure_empty,zero_mul,sum_const_zero,mul_zero,zero_add,Sum.elim_inr]
      by_cases h : a = a0
      · simp [h]
      · simp [h,Ne.symm h]
  · intro j _ hj
    simp [hj]
  · simp

open Filter Topology

private theorem meanState {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) (g : S → ℝ) :
    (∫ x, g x.1 ∂playLaw ρ f a0 φ st t) = ∫ s, g s ∂ρ := by
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have ht := playTake ρ f hf a0 φ hφ st hs 0 t (Nat.zero_le _)
  calc
    _ = ∫ (y : S × (Fin 0 → Rec Θ M A)), g y.1 ∂playLaw ρ f a0 φ st 0 := by
      rw [← ht,integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    _ = _ := by rw [playLaw,integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

theorem solution {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → S → ℝ) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (h0 : (∀ t x, st.p t x = 0) ∨ (∀ t x, φ.κ t x = Measure.dirac a0)) (T : ℕ) (hT : 0 < T) :
    avgPayoff ρ f a0 u φ st T = ∑ s, (ρ {s}).toReal * ∑ t, f t * u a0 t s := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have hperiod t (x : S × (Fin t → Rec Θ M A)) :
      (∑ r : Rec Θ M A, (stepLaw f a0 φ st t x {r}).toReal * u r.2.2 r.1 x.1) = ∑ θ, f θ * u a0 θ x.1 := by
    let Q := stepLaw f a0 φ st t x
    have : IsProbabilityMeasure Q := stepProb f hf a0 φ hφ st hs t x
    have ho (r : Rec Θ M A) (ha : r.2.2 ≠ a0) : Q {r} = 0 := by
      rcases r with ⟨θ,m,a⟩
      rw [show Q {(θ,m,a)} = _ from stepPoint f a0 φ st t x.1 x.2 θ m a]
      cases m with
      | inr _ => simp [ha]
      | inl j => rcases h0 with hp | hk
                 · simp [hp]
                 · simp [hk,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,ha,Ne.symm ha]
    calc
      _ = ∑ r : Rec Θ M A, (Q {r}).toReal * u a0 r.1 x.1 := by
        apply sum_congr rfl; intro r _
        by_cases h : r.2.2 = a0
        · simp [h,Q]
        · change (Q {r}).toReal * _ = _; simp [ho r h]
      _ = ∫ r, u a0 r.1 x.1 ∂Q := by rw [integral_fintype Integrable.of_finite]; rfl
      _ = ∫ θ, u a0 θ x.1 ∂Q.map Prod.fst := by rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      _ = _ := by
        rw [integral_fintype Integrable.of_finite]; apply sum_congr rfl; intro θ _
        rw [measureReal_def,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        change (Q {r | r.1 = θ}).toReal * _ = _
        rw [show Q {r | r.1 = θ} = _ from stepType f a0 φ hφ st hs t x.1 x.2 θ,ENNReal.toReal_ofReal (hf.1 _)]
  rw [stagePayoff ρ f hf a0 u φ hφ st hs]
  simp_rw [hperiod,meanState ρ f hf a0 φ hφ st hs _ (fun s => ∑ θ, f θ * u a0 θ s)]
  rw [integral_fintype Integrable.of_finite]; simp [measureReal_def,hT.ne']
