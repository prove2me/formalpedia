-- Prove2me | solution 1 for OffPolicyDRL.CrossFit.term_28_op1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T01:03:43.371559+00:00
-- url     : https://prove2.me/submissions/55c955bf-dfb7-40fb-b7f3-ee71c22c6182

import Definitions.hex_7b.hex_44.Def_OffPolicyDRL_CrossFit_Estimator

set_option autoImplicit false

section FrozenScorePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

private theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

private theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

private theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

private theorem q_measurable_bounded {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    Measurable M.q ∧ ∃ B : ℝ, ∀ x, ‖M.q x‖ ≤ B := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) (x : S × A) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hFm (k : ℕ) : Measurable (F k) := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    exact measurable_const.mul
      ((mean_measurable M hM).stronglyMeasurable.integral_kernel (κ := K k)).measurable
  constructor
  · change Measurable (fun x => ∑' k, F k x)
    exact Measurable.tsum hFm
  · refine ⟨∑' k, B k, ?_⟩
    intro x
    have hF (k : ℕ) : ‖F k x‖ ≤ B k := by
      letI : IsMarkovKernel (K k) := step_markov M hM k
      have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
        norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
      dsimp only [F, B]
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
    have hB : Summable B :=
      (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hsum : Summable (fun k => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
    change ‖∑' k, F k x‖ ≤ ∑' k, B k
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem target_policy_domination {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cη : ℝ) (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη) :
    M.ν0b ⊗ₘ M.πe ≤ ENNReal.ofReal Cη • (M.ν0b ⊗ₘ M.πb) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun p : S × A => d p.1 p.2) :=
    Kernel.measurable_rnDeriv M.πe M.πb
  have hdensity : M.πb.withDensity d = M.πe :=
    Kernel.ext (fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s))
  letI : IsMarkovKernel (M.πb.withDensity d) := hdensity ▸ hM.markov_πe
  have hne : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≠ ∞ := by
    have hset : MeasurableSet {x : S × A | d x.1 x.2 ≠ ∞} :=
      (hd (measurableSet_singleton (∞ : ℝ≥0∞))).compl
    apply (Measure.ae_compProd_iff hset).2
    exact Eventually.of_forall fun s => Kernel.rnDeriv_ne_top M.πe M.πb (a := s)
  have hdom : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≤ ENNReal.ofReal Cη := by
    filter_upwards [hne, hη] with x hx hbound
    rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_le_ofReal hbound
  rw [← hdensity, Measure.compProd_withDensity hd, ← withDensity_const]
  exact withDensity_mono hdom

private theorem accepted_jensen {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (CS' Cη : ℝ) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (qh : S × A → ℝ) (hqh : Measurable qh) (hqhb : ∃ C : ℝ, ∀ x, |qh x| ≤ C) :
    √(∫ o, (M.vOf' qh o.2.2.2 - M.v o.2.2.2) ^ 2 ∂M.obsLaw) ≤
      √(CS' * Cη) * M.normSA (fun x => qh x - M.q x) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let g (x : S × A) := qh x - M.q x
  let vdiff (s : S) := ∫ a, g (s, a) ∂M.πe s
  let next (o : S × A × ℝ × S) := o.2.2.2
  obtain ⟨hqm, B, hB⟩ := q_measurable_bounded M hM
  obtain ⟨C, hC⟩ := hqhb
  have hgm : Measurable g := hqh.sub hqm
  have hgn (x) : ‖g x‖ ≤ C + B := by
    exact (norm_sub_le _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hC x) (hB x))
  have hsqn (x) : ‖g x ^ 2‖ ≤ (C + B) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgn x) _
  have hvd (s) : vdiff s = M.vOf' qh s - M.v s := by
    have hfirst : Integrable (fun a : A => qh (s,a)) (M.πe s) :=
      integ_bounded (hqh.comp measurable_prodMk_left)
        (fun a => by simpa [Real.norm_eq_abs] using hC (s,a))
    have hsecond : Integrable (fun a : A => M.q (s,a)) (M.πe s) :=
      integ_bounded (hqm.comp measurable_prodMk_left) (fun a => hB (s,a))
    exact integral_sub hfirst hsecond
  have hvdm : Measurable vdiff :=
    (hgm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable
  have hvdn (s) : ‖vdiff s‖ ≤ C + B :=
    norm_integ_bounded (Eventually.of_forall fun a => hgn (s,a))
  have hsvd : Integrable (fun s => vdiff s ^ 2) M.ν0b := by
    apply integ_bounded (hvdm.pow_const 2) (C := (C + B) ^ 2)
    intro s
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvdn s) _
  have hse : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πe) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hsb : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πb) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hpoint (s) : vdiff s ^ 2 ≤ ∫ a, g (s,a) ^ 2 ∂M.πe s := by
    have hgs : Measurable (fun a => g (s,a)) := hgm.comp measurable_prodMk_left
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
      (show Even (2 : ℕ) by decide).convexOn_pow
    exact hconv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (integ_bounded hgs (fun a => hgn (s,a)))
      (integ_bounded (hgs.pow_const 2) (fun a => hsqn (s,a)))
  have hstep : (∫ s, vdiff s ^ 2 ∂M.ν0b) ≤ ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe) := by
    rw [Measure.integral_compProd hse]
    exact integral_mono hsvd (hse.integral_compProd) hpoint
  have hηstep : (∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe)) ≤
      Cη * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    have h := integral_mono_measure (target_policy_domination M hM Cη hη)
      (Eventually.of_forall fun x : S × A => sq_nonneg (g x))
      (hsb.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCη.le, smul_eq_mul] using h
  have hmnext : Measurable next := by fun_prop
  have hmap :
      (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) = ∫ s, vdiff s ^ 2 ∂(M.obsLaw.map next) :=
    (integral_map hmnext.aemeasurable (hvdm.pow_const 2).aestronglyMeasurable).symm
  have hCSstep : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤ CS' * ∫ s, vdiff s ^ 2 ∂M.ν0b := by
    rw [hmap]
    have h := integral_mono_measure hS'
      (Eventually.of_forall fun s => sq_nonneg (vdiff s))
      (hsvd.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCS'.le, smul_eq_mul] using h
  have hfin : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
      (CS' * Cη) * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    rw [mul_assoc]
    exact hCSstep.trans (mul_le_mul_of_nonneg_left (hstep.trans hηstep) hCS'.le)
  simp only [← hvd]
  change √(∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
    √(CS' * Cη) * √(∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb))
  simpa only [Real.sqrt_mul (mul_nonneg hCS'.le hCη.le)] using Real.sqrt_le_sqrt hfin

private theorem q_interval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    0 ≤ M.q x ∧ M.q x ≤ M.Rmax / (1 - M.γ) := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hmean (y : S × A) : 0 ≤ M.toMDP.meanReward y := by
    apply integral_nonneg_of_ae
    have hr : ∀ᵐ r ∂M.Rw y, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem y
    exact hr.mono fun _ h => h.1
  have hF (k : ℕ) : ‖F k‖ ≤ B k := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
      norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
    dsimp only [F, B]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
  have hB : Summable B :=
    (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hsum : Summable (fun k => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
  have hlim : ∑' k, B k = M.Rmax / (1 - M.γ) := by
    dsimp only [B]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one, div_eq_mul_inv, mul_comm]
  change 0 ≤ (∑' k, F k) ∧ (∑' k, F k) ≤ _
  constructor
  · apply tsum_nonneg
    exact fun k => mul_nonneg (pow_nonneg hM.γ_nonneg _) (integral_nonneg hmean)
  · rw [← hlim]
    exact (le_abs_self _).trans <|
      (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem eval_values {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (q' : S × A → ℝ) (hq' : Measurable q')
    {B : ℝ} (hB : ∀ x, 0 ≤ q' x ∧ q' x ≤ B) :
    Measurable (M.vOf' q') ∧ ∀ s, 0 ≤ M.vOf' q' s ∧ M.vOf' q' s ≤ B := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  refine ⟨(hq'.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable, ?_⟩
  intro s
  change 0 ≤ (∫ a, q' (s,a) ∂M.πe s) ∧ (∫ a, q' (s,a) ∂M.πe s) ≤ B
  refine ⟨integral_nonneg (fun a => (hB (s,a)).1), ?_⟩
  have hnorm : ∀ a, ‖q' (s,a)‖ ≤ B := fun a =>
    by simpa [Real.norm_of_nonneg (hB (s,a)).1] using (hB (s,a)).2
  exact (le_abs_self _).trans (norm_integ_bounded (Eventually.of_forall hnorm))

private theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

private theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb

private theorem obs_prob {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : IsProbabilityMeasure M.obsLaw := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private theorem obs_reward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    ∀ᵐ o ∂M.obsLaw, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let μ : Measure ((S × A) × ℝ × S) := (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)
  let pack (p : (S × A) × ℝ × S) : S × A × ℝ × S := (p.1.1, p.1.2, p.2.1, p.2.2)
  have hp : Measurable pack := by dsimp only [pack]; fun_prop
  change ∀ᵐ o ∂μ.map pack, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff hp.aemeasurable (measurableSet_Icc.preimage (by fun_prop))).2
  change ∀ᵐ p ∂(M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P), p.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
  refine Eventually.of_forall fun x => ?_
  change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

private theorem square_add_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
  have hf₂ : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hg₂ : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div _
  have hcross : (∫ x, f x * g x ∂μ) ≤
      √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    have hp : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
    refine (integral_mono hfg hp
      (fun x => by rw [← norm_mul, Real.norm_eq_abs]; exact le_abs_self _)).trans ?_
    simpa [Real.sqrt_eq_rpow, hhalf, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hholder
  have hf_nonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hg_nonneg : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hex : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
    funext x
    ring
  have hmul : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
  have hpart : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := hf₂.add hmul
  rw [hex, integral_add hpart hg₂, integral_add hf₂ hmul,
    integral_const_mul, add_sq, Real.sq_sqrt hf_nonneg, Real.sq_sqrt hg_nonneg]
  linarith

private theorem square_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Integrable (fun x => g x ^ 2) μ)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, f x ^ 2 ∂μ) ≤ c ^ 2 * (∫ x, g x ^ 2 ∂μ) := by
  have hpow : ∀ᵐ x ∂μ, f x ^ 2 ≤ c ^ 2 * g x ^ 2 := by
    filter_upwards [hp] with x hx
    have hh := pow_le_pow_left₀ (norm_nonneg (f x)) hx 2
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using hh
  have hright : Integrable (fun x => c ^ 2 * g x ^ 2) μ := hg.const_mul _
  have hleft : Integrable (fun x => f x ^ 2) μ := by
    refine hright.mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hpow] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hi := integral_mono_ae hleft hright hpow
  rw [integral_const_mul] at hi
  exact ⟨hleft, hi⟩

theorem replayedTerm28Variance {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hw : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (wh : S → ℝ) (hwh : Measurable wh) (hwhb : ∀ s, 0 ≤ wh s ∧ wh s ≤ Cw)
    (qh : S × A → ℝ) (hqh : Measurable qh)
    (hqhb : ∀ x, 0 ≤ qh x ∧ qh x ≤ M.Rmax / (1 - M.γ)) :
    variance (fun o => M.ψ wh qh o - M.ψ M.w M.q o) M.obsLaw ≤
      2 * (Cη * M.Rmax / (1 - M.γ)) ^ 2 * M.normS (fun s => wh s - M.w s) ^ 2 +
        2 * (Cw * Cη * (1 + M.γ * √(CS' * Cη))) ^ 2 *
          M.normSA (fun x => qh x - M.q x) ^ 2 := by
  letI : IsProbabilityMeasure M.obsLaw := obs_prob M hM
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  let O := S × A × ℝ × S
  let B := M.Rmax / (1 - M.γ)
  have hB : 0 ≤ B := div_nonneg hM.bounded.rmax_nonneg (sub_nonneg.mpr hM.γ_lt_one.le)
  have hBR : B * (1 - M.γ) = M.Rmax :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hM.γ_lt_one.ne')
  let sa (o : O) : S × A := (o.1, o.2.1)
  let sr (o : O) : ℝ := o.2.2.1
  let sn (o : O) : S := o.2.2.2
  let η (o : O) : ℝ := M.η (sa o).1 (sa o).2
  let ew (s : S) := wh s - M.w s
  let eq (x : S × A) := qh x - M.q x
  let ev (s : S) := M.vOf' qh s - M.v s
  let W (o : O) := ew o.1
  let Q (o : O) := -(eq (sa o))
  let V (o : O) := ev (sn o)
  let T (o : O) := sr o + M.γ * M.v (sn o) - M.q (sa o)
  let D₁ (o : O) := W o * η o * T o
  let D₂ (o : O) := wh o.1 * η o * (Q o + M.γ * V o)
  let sqInt (f : O → ℝ) : ℝ := ∫ o, f o ^ 2 ∂M.obsLaw
  obtain ⟨hqm, _, _⟩ := q_measurable_bounded M hM
  have hv : Measurable M.v ∧ ∀ s, 0 ≤ M.v s ∧ M.v s ≤ B :=
    eval_values M hM M.q hqm (q_interval M hM)
  obtain ⟨hvm, hvb⟩ := hv
  obtain ⟨hvhm, hvhb⟩ := eval_values M hM qh hqh hqhb
  have hwmeas : Measurable M.w :=
    (Measure.measurable_rnDeriv M.occ M.ν0b).ennreal_toReal
  have hewm : Measurable ew := hwh.sub hwmeas
  have heqm : Measurable eq := hqh.sub hqm
  have hsa : Measurable sa := by dsimp only [sa]; fun_prop
  have hsr : Measurable sr := by dsimp only [sr]; fun_prop
  have hsn : Measurable sn := by dsimp only [sn]; fun_prop
  have hEm : Measurable η :=
    (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal.comp hsa
  have hηO : ∀ᵐ o ∂M.obsLaw, η o ≤ Cη := by
    have hh : ∀ᵐ x ∂M.obsLaw.map sa, M.η x.1 x.2 ≤ Cη := by
      rw [obs_state_action M hM]
      exact hη
    exact ae_of_ae_map hsa.aemeasurable hh
  have hwO : ∀ᵐ o : O ∂M.obsLaw, M.w o.1 ≤ Cw := by
    have hh : ∀ᵐ s ∂M.obsLaw.map Prod.fst, M.w s ≤ Cw := by
      rw [obs_state M hM]
      exact hw
    exact ae_of_ae_map measurable_fst.aemeasurable hh
  have hWm : Measurable W := hewm.comp measurable_fst
  have hQm : Measurable Q := (heqm.comp hsa).neg
  have hVm : Measurable V := (hvhm.sub hvm).comp hsn
  have hTm : Measurable T := (hsr.add (measurable_const.mul (hvm.comp hsn))).sub (hqm.comp hsa)
  have hD₁m : Measurable D₁ := (hWm.mul hEm).mul hTm
  have hD₂m : Measurable D₂ :=
    ((hwh.comp measurable_fst).mul hEm).mul (hQm.add (measurable_const.mul hVm))
  have hW : MemLp W 2 M.obsLaw := MemLp.of_bound hWm.aestronglyMeasurable Cw (by
    filter_upwards [hwO] with o ho
    change ‖wh o.1 - M.w o.1‖ ≤ Cw
    rw [Real.norm_eq_abs]
    have hwpos : 0 ≤ M.w o.1 := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith [(hwhb o.1).1], by linarith [(hwhb o.1).2]⟩)
  have hQ : MemLp Q 2 M.obsLaw := MemLp.of_bound hQm.aestronglyMeasurable B (by
    refine Eventually.of_forall fun o => ?_
    change ‖-(qh (sa o) - M.q (sa o))‖ ≤ B
    rw [norm_neg, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hqhb (sa o)).1, (q_interval M hM (sa o)).2],
      by linarith [(hqhb (sa o)).2, (q_interval M hM (sa o)).1]⟩)
  have hV : MemLp V 2 M.obsLaw := MemLp.of_bound hVm.aestronglyMeasurable B (by
    refine Eventually.of_forall fun o => ?_
    change ‖M.vOf' qh (sn o) - M.v (sn o)‖ ≤ B
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hvhb (sn o)).1, (hvb (sn o)).2],
      by linarith [(hvhb (sn o)).2, (hvb (sn o)).1]⟩)
  have hTD : ∀ᵐ o ∂M.obsLaw, ‖T o‖ ≤ B := by
    filter_upwards [obs_reward M hM] with o hr
    have hmul := mul_le_mul_of_nonneg_left (hvb (sn o)).2 hM.γ_nonneg
    have hmul0 := mul_nonneg hM.γ_nonneg (hvb (sn o)).1
    change sr o ∈ Set.Icc (0 : ℝ) M.Rmax at hr
    change ‖sr o + M.γ * M.v (sn o) - M.q (sa o)‖ ≤ B
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨by linarith [hr.1, (q_interval M hM (sa o)).2], ?_⟩
    nlinarith [hr.2, (q_interval M hM (sa o)).1]
  have hηpos (o : O) : 0 ≤ η o := ENNReal.toReal_nonneg
  have h₁pt : ∀ᵐ o ∂M.obsLaw, ‖D₁ o‖ ≤ (Cη * B) * ‖W o‖ := by
    filter_upwards [hηO, hTD] with o he ht
    dsimp only [D₁]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hηpos o)]
    calc
      _ = (η o * ‖T o‖) * ‖W o‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul he ht (norm_nonneg _) hCη.le) (norm_nonneg _)
  let Z (o : O) := Q o + M.γ * V o
  have hZ : MemLp Z 2 M.obsLaw := hQ.add (hV.const_mul M.γ)
  have h₂pt : ∀ᵐ o ∂M.obsLaw, ‖D₂ o‖ ≤ (Cw * Cη) * ‖Z o‖ := by
    filter_upwards [hηO] with o ho
    change ‖(wh o.1 * η o) * Z o‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hwhb o.1).1, Real.norm_of_nonneg (hηpos o)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hwhb o.1).2 ho (hηpos o) hCw.le) (norm_nonneg _)
  obtain ⟨hD₁i, h₁⟩ := square_domination hD₁m hW.integrable_sq (mul_nonneg hCη.le hB) h₁pt
  obtain ⟨hD₂i, h₂⟩ := square_domination hD₂m hZ.integrable_sq (mul_nonneg hCw.le hCη.le) h₂pt
  have heW : sqInt W = M.normS ew ^ 2 := by
    change (∫ o : O, ew o.1 ^ 2 ∂M.obsLaw) = _
    rw [← integral_map measurable_fst.aemeasurable (hewm.pow_const 2).aestronglyMeasurable,
      obs_state M hM, Model.normS, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hQroot : √(sqInt Q) = M.normSA eq := by
    change √(∫ o, (-(eq (sa o))) ^ 2 ∂M.obsLaw) = _
    simp only [neg_sq]
    rw [← integral_map hsa.aemeasurable (heqm.pow_const 2).aestronglyMeasurable,
      obs_state_action M hM]
    rfl
  have hVroot : √(sqInt V) ≤ √(CS' * Cη) * M.normSA eq :=
    accepted_jensen M hM CS' Cη hCS' hCη hS' hη qh hqh
      ⟨B, fun x => by rw [abs_of_nonneg (hqhb x).1]; exact (hqhb x).2⟩
  have hVscaled : √(sqInt (fun o => M.γ * V o)) = M.γ * √(sqInt V) := by
    simp only [sqInt, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg M.γ),
      Real.sqrt_sq hM.γ_nonneg]
  have hqnorm : 0 ≤ M.normSA eq := Real.sqrt_nonneg _
  have hZbound : sqInt Z ≤ ((1 + M.γ * √(CS' * Cη)) * M.normSA eq) ^ 2 := by
    refine (square_add_integral hQ (hV.const_mul M.γ)).trans ?_
    change (√(sqInt Q) + √(sqInt (fun o => M.γ * V o))) ^ 2 ≤ _
    rw [hQroot, hVscaled]
    apply pow_le_pow_left₀ (add_nonneg hqnorm (mul_nonneg hM.γ_nonneg (Real.sqrt_nonneg _)))
    calc
      _ ≤ M.normSA eq + M.γ * (√(CS' * Cη) * M.normSA eq) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hVroot hM.γ_nonneg) _
      _ = _ := by ring
  let shift := (1 - M.γ) * ((∫ s, M.vOf' qh s ∂M.ν0e) - ∫ s, M.v s ∂M.ν0e)
  have he :
      (fun o => M.ψ wh qh o - M.ψ M.w M.q o) = fun o => (D₁ o + D₂ o) + shift := by
    funext o
    unfold Model.ψ
    dsimp only [D₁, D₂, W, Q, V, T, η, ew, eq, ev, shift, sa, sr, sn]
    have hval : M.vOf' M.q = M.v := rfl
    rw [hval]
    ring
  have hsumMeas : AEStronglyMeasurable (fun o => D₁ o + D₂ o) M.obsLaw :=
    (hD₁m.add hD₂m).aestronglyMeasurable
  rw [he, variance_add_const hsumMeas shift]
  have hpoint (o : O) : (D₁ o + D₂ o) ^ 2 ≤ 2 * D₁ o ^ 2 + 2 * D₂ o ^ 2 := by
    nlinarith [sq_nonneg (D₁ o - D₂ o)]
  have hmajor : Integrable (fun o => 2 * D₁ o ^ 2 + 2 * D₂ o ^ 2) M.obsLaw :=
    (hD₁i.const_mul 2).add (hD₂i.const_mul 2)
  have hminor : Integrable (fun o => (D₁ o + D₂ o) ^ 2) M.obsLaw :=
    hmajor.mono' ((hD₁m.add hD₂m).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun o => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint o)
  have hsum := integral_mono hminor hmajor hpoint
  have hleft : Integrable (fun o => 2 * D₁ o ^ 2) M.obsLaw := hD₁i.const_mul 2
  have hright : Integrable (fun o => 2 * D₂ o ^ 2) M.obsLaw := hD₂i.const_mul 2
  rw [integral_add hleft hright, integral_const_mul, integral_const_mul] at hsum
  refine (variance_le_expectation_sq hsumMeas).trans (hsum.trans ?_)
  have h₁' : sqInt D₁ ≤ (Cη * B) ^ 2 * sqInt W := h₁
  have h₂' : sqInt D₂ ≤ (Cw * Cη) ^ 2 * sqInt Z := h₂
  change 2 * sqInt D₁ + 2 * sqInt D₂ ≤ _
  rw [heW] at h₁'
  calc
    _ ≤ 2 * ((Cη * B) ^ 2 * M.normS ew ^ 2) +
        2 * ((Cw * Cη) ^ 2 * (((1 + M.γ * √(CS' * Cη)) * M.normSA eq) ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁' (by norm_num)) (mul_le_mul_of_nonneg_left
        (h₂'.trans (mul_le_mul_of_nonneg_left hZbound (sq_nonneg _))) (by norm_num))
    _ = _ := by simp only [B, ew, eq, mul_div_assoc, mul_pow]; ring

end OffPolicyDRL.CrossFit


namespace OffPolicyDRL.CrossFit

/-- A jointly measurable family of fitted nuisances gives a jointly measurable score. -/
theorem frozenScore_jointMeasurable {S A T : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace T] [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (W : T → S → ℝ) (Q : T → S × A → ℝ)
    (hW : Measurable (Function.uncurry W)) (hQ : Measurable (Function.uncurry Q)) :
    Measurable (fun p : T × (S × A × ℝ × S) => M.ψ (W p.1) (Q p.1) p.2) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0e := hM.prob_ν0e
  let κ : Kernel (T × S) A := M.πe.comap Prod.snd measurable_snd
  have hQ' : Measurable (fun p : (T × S) × A => Q p.1.1 (p.1.2, p.2)) :=
    hQ.comp (by fun_prop : Measurable (fun p : (T × S) × A => (p.1.1, (p.1.2, p.2))))
  have hV : Measurable (fun p : T × S => M.vOf' (Q p.1) p.2) := by
    simpa only [κ, Model.vOf', MDP.vOf, Kernel.comap_apply] using
      (hQ'.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have anchor : Measurable (fun t => ∫ s, M.vOf' (Q t) s ∂M.ν0e) :=
    (hV.stronglyMeasurable.integral_prod_right' (ν := M.ν0e)).measurable
  have wm : Measurable (fun p : T × (S × A × ℝ × S) => W p.1 p.2.1) :=
    hW.comp (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.1, p.2.1)))
  have qm : Measurable (fun p : T × (S × A × ℝ × S) => Q p.1 (p.2.1, p.2.2.1)) :=
    hQ.comp (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.1, (p.2.1, p.2.2.1))))
  have vm : Measurable (fun p : T × (S × A × ℝ × S) => M.vOf' (Q p.1) p.2.2.2.2) :=
    hV.comp (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.1, p.2.2.2.2)))
  have em : Measurable (fun p : T × (S × A × ℝ × S) => M.η p.2.1 p.2.2.1) :=
    (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal.comp
      (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.2.1, p.2.2.1)))
  have rm : Measurable (fun p : T × (S × A × ℝ × S) => p.2.2.2.1) := by fun_prop
  exact (measurable_const.mul (anchor.comp measurable_fst)).add
    ((wm.mul em).mul ((rm.add (measurable_const.mul vm)).sub qm))

/-- A frozen score is square integrable under the exact observation law. The
anchor is a fixed real number at each frozen training tuple. -/
theorem frozenScore_memLp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cw Cη : ℝ) (hCw : 0 ≤ Cw) (hCη : 0 ≤ Cη)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (W : S → ℝ) (Q : S × A → ℝ) (hW : Measurable W) (hQ : Measurable Q)
    (hWb : ∀ᵐ s ∂M.ν0b, 0 ≤ W s ∧ W s ≤ Cw)
    (hQb : ∀ x, 0 ≤ Q x ∧ Q x ≤ M.Rmax / (1 - M.γ)) : MemLp (M.ψ W Q) 2 M.obsLaw := by
  letI : IsProbabilityMeasure M.obsLaw := obs_prob M hM
  let X := S × A × ℝ × S
  let sa (o : X) : S × A := (o.1, o.2.1)
  have hsa : Measurable sa := by dsimp [sa]; fun_prop
  let B := M.Rmax / (1 - M.γ)
  have hB : 0 ≤ B := div_nonneg hM.bounded.rmax_nonneg (sub_nonneg.mpr hM.γ_lt_one.le)
  have hv := (eval_values M hM Q hQ hQb).2
  have hψ : Measurable (M.ψ W Q) := by
    have h := frozenScore_jointMeasurable M hM (fun _ : Unit => W) (fun _ : Unit => Q)
      (hW.comp measurable_snd) (hQ.comp measurable_snd)
    exact h.comp (measurable_const.prodMk measurable_id : Measurable (fun o : X => ((), o)))
  have hw : ∀ᵐ o : X ∂M.obsLaw, 0 ≤ W o.1 ∧ W o.1 ≤ Cw := by
    have h : ∀ᵐ s ∂M.obsLaw.map Prod.fst, 0 ≤ W s ∧ W s ≤ Cw := by
      rwa [obs_state M hM]
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have he : ∀ᵐ o : X ∂M.obsLaw, M.η (sa o).1 (sa o).2 ≤ Cη := by
    have h : ∀ᵐ x ∂M.obsLaw.map sa, M.η x.1 x.2 ≤ Cη := by
      change ∀ᵐ x ∂M.obsLaw.map (fun o => (o.1, o.2.1)), M.η x.1 x.2 ≤ Cη
      rwa [obs_state_action M hM]
    exact ae_of_ae_map hsa.aemeasurable h
  let C := (1 - M.γ) * ∫ s, M.vOf' Q s ∂M.ν0e
  let D := M.Rmax + M.γ * B + B
  refine MemLp.of_bound hψ.aestronglyMeasurable (‖C‖ + (Cw * Cη) * D) ?_
  filter_upwards [hw, he, obs_reward M hM] with o how hoe hor
  let v := M.vOf' Q o.2.2.2
  let r := o.2.2.1
  let z := r + M.γ * v - Q (sa o)
  have hη0 : 0 ≤ M.η (sa o).1 (sa o).2 := ENNReal.toReal_nonneg
  have hγv : M.γ * v ≤ M.γ * B :=
    mul_le_mul_of_nonneg_left (hv o.2.2.2).2 hM.γ_nonneg
  have hγv0 : 0 ≤ M.γ * v := mul_nonneg hM.γ_nonneg (hv o.2.2.2).1
  have hz : ‖z‖ ≤ D := by
    rw [Real.norm_eq_abs, abs_le]
    have hq0 := (hQb (sa o)).1
    have hqB : Q (sa o) ≤ B := (hQb (sa o)).2
    change r ∈ Set.Icc (0 : ℝ) M.Rmax at hor
    dsimp [z, D]
    constructor <;> linarith [hor.1, hor.2, hM.bounded.rmax_nonneg, hB,
      mul_nonneg hM.γ_nonneg hB]
  change ‖C + (W o.1 * M.η (sa o).1 (sa o).2) * z‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg how.1, Real.norm_of_nonneg hη0]
  exact mul_le_mul (mul_le_mul how.2 hoe hη0 hCw) hz (norm_nonneg _) (mul_nonneg hCw hCη)

theorem frozen_true_q_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.q :=
  (q_measurable_bounded M hM).1

theorem frozen_true_q_bounds {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    0 ≤ M.q x ∧ M.q x ≤ M.Rmax / (1 - M.γ) := q_interval M hM x

theorem frozen_obs_probability {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : IsProbabilityMeasure M.obsLaw := obs_prob M hM

end OffPolicyDRL.CrossFit
end FrozenScorePacket

section FoldProductPacket
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace OffPolicyDRL.CrossFit

theorem foldIdx_injective (j : Fin 2) (n : ℕ) : Function.Injective (foldIdx j n) := by
  intro a b hab
  apply Fin.ext
  exact Nat.add_left_cancel hab

theorem foldIdx_ne_other (j : Fin 2) (n : ℕ)
    (k : Fin (foldSize j n)) (l : Fin (foldSize (1 - j) n)) :
    foldIdx j n k ≠ foldIdx (1 - j) n l := by
  fin_cases j
  · intro h
    change foldIdx 0 n k = foldIdx 1 n l at h
    have hk := k.isLt
    simp [foldIdx, foldSize] at h hk
    omega
  · intro h
    change foldIdx 1 n k = foldIdx 0 n l at h
    have hl := l.isLt
    change l.val < foldSize 0 n at hl
    simp [foldIdx, foldSize] at h hl
    omega

theorem indep_finite_blocks {Ω X I J : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype I] [Fintype J] {μ : Measure Ω}
    (W : ℕ → Ω → X) (hW : ∀ n, Measurable (W n)) (hInd : iIndepFun W μ)
    (a : I → ℕ) (b : J → ℕ) (hdisj : ∀ i j, a i ≠ b j) :
    IndepFun (fun ω i => W (a i) ω) (fun ω j => W (b j) ω) μ := by
  let left := Finset.univ.image a
  let right := Finset.univ.image b
  have hl (i : I) : a i ∈ left := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hr (i : J) : b i ∈ right := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hd : Disjoint left right := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i, _, ex⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, ey⟩ := Finset.mem_image.mp hy
    exact hdisj i j (ex.trans ey.symm))
  let fa (z : (i : left) → X) (i : I) := z ⟨a i, hl i⟩
  let fb (z : (i : right) → X) (i : J) := z ⟨b i, hr i⟩
  have hfa : Measurable fa := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hfb : Measurable fb := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have h := iIndepFun.indepFun_finset left right hd hInd hW
  exact h.comp hfa hfb

theorem heldOut_product_law {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : ℕ → Ω → S × A × ℝ × S) (hO : ∀ i, Measurable (O i)) (hind : iIndepFun O μ)
    (ν : Measure (S × A × ℝ × S)) (hlaw : ∀ i, HasLaw (O i) ν μ) (j : Fin 2) (n : ℕ) :
    μ.map (fun ω => (foldData O j n ω, foldData O (1 - j) n ω)) =
      (μ.map (foldData O j n)).prod
        (Measure.pi fun _ : Fin (foldSize (1 - j) n) => ν) := by
  have ha : Measurable (foldData O j n) :=
    measurable_pi_lambda _ (fun i => hO (foldIdx j n i))
  have hb : Measurable (foldData O (1 - j) n) :=
    measurable_pi_lambda _ (fun i => hO (foldIdx (1 - j) n i))
  have hd : IndepFun (foldData O j n) (foldData O (1 - j) n) μ :=
    indep_finite_blocks O hO hind (foldIdx j n) (foldIdx (1 - j) n) (foldIdx_ne_other j n)
  have hi := hind.precomp (foldIdx_injective (1 - j) n)
  have hm := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin (foldSize (1 - j) n) => (hO (foldIdx (1 - j) n i)).aemeasurable)).mp hi
  change μ.map (foldData O (1 - j) n) =
    Measure.pi (fun i : Fin (foldSize (1 - j) n) => μ.map (O (foldIdx (1 - j) n i))) at hm
  rw [hd.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable, hm]
  congr 1
  congr 1
  funext i
  exact (hlaw (foldIdx (1 - j) n i)).map_eq

example : foldSize (0 : Fin 2) 1 = 0 ∧
    ((List.ofFn (foldIdx (1 : Fin 2) 5)) : List ℕ) = [2, 3, 4] := by decide

end OffPolicyDRL.CrossFit
end FoldProductPacket

section FoldMomentPacket
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

noncomputable def centeredFold {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (n : ℕ) (f : X → ℝ) (z : Fin n → X) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ k, (f (z k) - ∫ x, f x ∂ν)

theorem centeredFold_measurable {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (n : ℕ) {f : X → ℝ} (hf : Measurable f) : Measurable (centeredFold ν n f) := by
  unfold centeredFold
  fun_prop

theorem centeredFold_L2 {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) {f : X → ℝ} (hf : MemLp f 2 ν) :
    MemLp (centeredFold ν n f) 2 (Measure.pi (fun _ : Fin n => ν)) := by
  let C := ∫ x, f x ∂ν
  let g (k : Fin n) (z : Fin n → X) := f (z k) - C
  have hg : ∀ k, MemLp (g k) 2 (Measure.pi (fun _ : Fin n => ν)) := fun k =>
    (hf.sub (memLp_const C)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => ν) k)
  have hs := memLp_finsetSum' (univ : Finset (Fin n)) (fun k _ => hg k)
  have hs' := hs.const_mul ((√(n : ℝ))⁻¹)
  have e : (∑ k : Fin n, g k) = (fun z : Fin n → X => ∑ k, g k z) :=
    funext (fun z => Finset.sum_apply z Finset.univ g)
  rw [e] at hs'
  exact hs' 

theorem centeredFold_mean {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫ z, centeredFold ν n f z ∂Measure.pi (fun _ : Fin n => ν) = 0 := by
  let C := ∫ x, f x ∂ν
  let g (x : X) := f x - C
  have hfg : MemLp g 2 ν := hf.sub (memLp_const C)
  have hI : Integrable g ν := hfg.integrable (by norm_num)
  have hg : ∫ x, g x ∂ν = 0 := by
    unfold g
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const C)]
    simp [C, measureReal_def]
  change (∫ z : Fin n → X, (√(n : ℝ))⁻¹ * ∑ k, g (z k) ∂Measure.pi (fun _ => ν)) = 0
  rw [integral_const_mul, integral_finsetSum _]
  · simp only [integral_comp_eval (μ := fun _ : Fin n => ν) hfg.aestronglyMeasurable, hg,
      sum_const_zero, mul_zero]
  · intro i _
    exact integrable_comp_eval (μ := fun _ : Fin n => ν) (i := i) hI

theorem centeredFold_variance {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) {f : X → ℝ} (hf : MemLp f 2 ν) :
    variance (centeredFold ν n f) (Measure.pi (fun _ : Fin n => ν)) = variance f ν := by
  let C := ∫ x, f x ∂ν
  let g (x : X) := f x - C
  have hfg : MemLp g 2 ν := hf.sub (memLp_const C)
  have hs : variance (fun z : Fin n → X => ∑ k, g (z k)) (Measure.pi (fun _ => ν)) =
      ∑ _ : Fin n, variance g ν := by
    have e : (∑ i : Fin n, fun z : Fin n → X => g (z i)) = (fun z => ∑ i, g (z i)) := by
      funext z
      exact Finset.sum_apply z Finset.univ (fun i : Fin n => fun w : Fin n → X => g (w i))
    rw [← e]
    exact variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ => g) (fun _ => hfg)
  have hg : variance g ν = variance f ν := by
    change variance (fun x => f x - C) ν = _
    exact variance_sub_const hf.aestronglyMeasurable C
  unfold centeredFold
  change variance (fun z : Fin n → X => (√(n : ℝ))⁻¹ * ∑ k, g (z k)) _ = _
  rw [variance_const_mul, hs, hg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc]
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [inv_mul_cancel₀ hnr.ne', one_mul]

theorem centeredFold_tail {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) {f : X → ℝ} (hf : MemLp f 2 ν) {r : ℝ} (hr : 0 < r) :
    (Measure.pi (fun _ : Fin n => ν)) {z | r ≤ |centeredFold ν n f z|} ≤
      ENNReal.ofReal (variance f ν / r ^ 2) := by
  have h := meas_ge_le_variance_div_sq (centeredFold_L2 ν n hf) hr
  rw [centeredFold_mean ν n hf, centeredFold_variance ν n hn hf] at h
  simpa only [sub_zero] using h

end OffPolicyDRL.CrossFit
end FoldMomentPacket

section FoldTailPacket
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

theorem product_tail_bound {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (α : Measure T) (β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {G : Set T} (hG : MeasurableSet G) {E : Set (T × X)} (hE : MeasurableSet E)
    (c : ℝ≥0∞) (h : ∀ t ∈ G, β (Prod.mk t ⁻¹' E) ≤ c) :
    (α.prod β) E ≤ α Gᶜ + c := by
  classical
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ t, c + Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) t ∂α := by
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ G
      · simpa [ht] using h t ht
      · have hβ : β (Prod.mk t ⁻¹' E) ≤ (1 : ℝ≥0∞) := by
          simpa using (measure_mono (μ := β) (Set.subset_univ (Prod.mk t ⁻¹' E)))
        exact hβ.trans (by simpa [ht] using (le_add_self : (1 : ℝ≥0∞) ≤ c + 1))
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hG.compl]
      simp [add_comm]

theorem heldOut_centered_tail {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (α : Measure T) (ν : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) (F : T → X → ℝ) (hF : Measurable (Function.uncurry F))
    (G : Set T) (hG : MeasurableSet G) (B r : ℝ) (hr : 0 < r)
    (hb : ∀ t ∈ G, MemLp (F t) 2 ν ∧ variance (F t) ν ≤ B) :
    (α.prod (Measure.pi (fun _ : Fin n => ν)))
      {p : T × (Fin n → X) | r ≤ |centeredFold ν n (F p.1) p.2|} ≤
      α Gᶜ + ENNReal.ofReal (B / r ^ 2) := by
  let Y (p : T × (Fin n → X)) := centeredFold ν n (F p.1) p.2
  have hcenter : Measurable (fun t => ∫ x, F t x ∂ν) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hEval (k : Fin n) : Measurable (fun p : T × (Fin n → X) => F p.1 (p.2 k)) :=
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hY : Measurable Y := by
    change Measurable (fun p : T × (Fin n → X) =>
      (√(n : ℝ))⁻¹ * ∑ k, (F p.1 (p.2 k) - ∫ x, F p.1 x ∂ν))
    exact measurable_const.mul (Finset.measurable_sum Finset.univ
      (fun k _ => (hEval k).sub (hcenter.comp measurable_fst)))
  refine product_tail_bound α _ hG
    (show MeasurableSet {p : T × (Fin n → X) | r ≤ |Y p|} from measurableSet_le measurable_const hY.abs)
    _ ?_
  intro t ht
  have row := centeredFold_tail ν n hn (hb t ht).1 hr
  exact row.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hb t ht).2 (sq_nonneg r)))

end OffPolicyDRL.CrossFit
end FoldTailPacket

section ConcentrationPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem arbitrarilySmallFoldBound (K r : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal (K * d ^ 2 / r ^ 2) < ε := by
  have hf : Continuous (fun d : ℝ => ENNReal.ofReal (K * d ^ 2 / r ^ 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have ht : Tendsto (fun d : ℝ => ENNReal.ofReal (K * d ^ 2 / r ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh : ContinuousWithinAt (fun d : ℝ => ENNReal.ofReal (K * d ^ 2 / r ^ 2))
        (Set.Ioi 0) 0 := hf.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt] using hh
  have hp : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  exact (hp.and (ht.eventually_lt_const hε)).exists

private theorem measurable_centeredFold_prod {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ) (F : T → X → ℝ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : T × (Fin k → X) => centeredFold ν k (F p.1) p.2) := by
  have hcenter : Measurable (fun t => ∫ x, F t x ∂ν) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hEval (i : Fin k) : Measurable (fun p : T × (Fin k → X) => F p.1 (p.2 i)) :=
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  change Measurable (fun p : T × (Fin k → X) =>
    (√(k : ℝ))⁻¹ * ∑ i, (F p.1 (p.2 i) - ∫ x, F p.1 x ∂ν))
  exact measurable_const.mul (Finset.measurable_sum Finset.univ
    (fun i _ => (hEval i).sub (hcenter.comp measurable_fst)))

/-- Plug an L² error bound into the independent held-out finite-fold tail bound. -/
theorem heldOut_convergesInMeasure
    {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure (S × A × ℝ × S)) [IsProbabilityMeasure ν]
    (O : ℕ → Ω → S × A × ℝ × S) (hO : ∀ i, Measurable (O i)) (hind : iIndepFun O μ)
    (hlaw : ∀ i, HasLaw (O i) ν μ) (j : Fin 2)
    (F : (n : ℕ) → (Fin (foldSize j n) → S × A × ℝ × S) → (S × A × ℝ × S) → ℝ)
    (a b : (n : ℕ) → (Fin (foldSize j n) → S × A × ℝ × S) → ℝ)
    (hF : ∀ n, Measurable (Function.uncurry (F n)))
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hLp : ∀ n t, MemLp (F n t) 2 ν)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hvar : ∀ n t, variance (F n t) ν ≤ K₁ * (a n t) ^ 2 + K₂ * (b n t) ^ 2)
    (ha0 : TendstoInMeasure μ (fun n ω => a n (foldData O j n ω)) atTop (fun _ => 0))
    (hb0 : TendstoInMeasure μ (fun n ω => b n (foldData O j n ω)) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => centeredFold ν (foldSize (1 - j) n)
      (F n (foldData O j n ω)) (foldData O (1 - j) n ω)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at ha0 hb0 ⊢
  intro r hr
  simp only [sub_zero, Real.norm_eq_abs] at ha0 hb0 ⊢
  refine ENNReal.tendsto_nhds_zero.mpr (fun ε hε => ?_)
  obtain ⟨d, hd, hsmall⟩ := arbitrarilySmallFoldBound (K₁ + K₂) r ε hε
  let c := ENNReal.ofReal ((K₁ + K₂) * d ^ 2 / r ^ 2)
  have ht := (ha0 d hd).add (hb0 d hd)
  have ht' := ht.add (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ)))
  have he := ht'.eventually_lt_const (show (0 : ℝ≥0∞) + 0 + c < ε by simpa [c] using hsmall)
  filter_upwards [he] with n hn
  let α := μ.map (foldData O j n)
  have htrain : Measurable (foldData O j n) := measurable_pi_lambda _ (fun k => hO (foldIdx j n k))
  have htest : Measurable (foldData O (1 - j) n) :=
    measurable_pi_lambda _ (fun k => hO (foldIdx (1 - j) n k))
  haveI : IsProbabilityMeasure α := Measure.isProbabilityMeasure_map htrain.aemeasurable
  let G := {t | |a n t| < d ∧ |b n t| < d}
  have hG : MeasurableSet G :=
    (measurableSet_lt (ha n).abs measurable_const).inter (measurableSet_lt (hb n).abs measurable_const)
  have hbad : α Gᶜ ≤ μ {ω | d ≤ |a n (foldData O j n ω)|} + μ {ω | d ≤ |b n (foldData O j n ω)|} := by
    change (μ.map (foldData O j n)) Gᶜ ≤ _
    rw [Measure.map_apply htrain hG.compl]
    have hsub : (foldData O j n) ⁻¹' Gᶜ ⊆
        {ω | d ≤ |a n (foldData O j n ω)|} ∪ {ω | d ≤ |b n (foldData O j n ω)|} := by
      intro ω hω
      change ¬ (|a n (foldData O j n ω)| < d ∧ |b n (foldData O j n ω)| < d) at hω
      exact (not_and_or.mp hω).imp le_of_not_gt le_of_not_gt
    exact (measure_mono hsub).trans (measure_union_le _ _)
  by_cases hk : foldSize (1 - j) n = 0
  · have hs : {ω | r ≤ |centeredFold ν (foldSize (1 - j) n)
        (F n (foldData O j n ω)) (foldData O (1 - j) n ω)|} = ∅ := by
      ext ω
      simp [centeredFold, hk, not_le.mpr hr]
    rw [hs, measure_empty]
    exact zero_le
  · let E := {p : (Fin (foldSize j n) → S × A × ℝ × S) ×
        (Fin (foldSize (1 - j) n) → S × A × ℝ × S) |
        r ≤ |centeredFold ν (foldSize (1 - j) n) (F n p.1) p.2|}
    have hEm : MeasurableSet E := measurableSet_le measurable_const
      (measurable_centeredFold_prod ν _ (F n) (hF n)).abs
    have hpush := heldOut_product_law O hO hind ν hlaw j n
    have heq : μ {ω | r ≤ |centeredFold ν (foldSize (1 - j) n)
        (F n (foldData O j n ω)) (foldData O (1 - j) n ω)|} =
        (α.prod (Measure.pi (fun _ : Fin (foldSize (1 - j) n) => ν))) E := by
      change μ ((fun ω => (foldData O j n ω, foldData O (1 - j) n ω)) ⁻¹' E) = _
      rw [← hpush, Measure.map_apply (htrain.prodMk htest) hEm]
    have hrow (t) (ht : t ∈ G) : MemLp (F n t) 2 ν ∧
        variance (F n t) ν ≤ (K₁ + K₂) * d ^ 2 := by
      change |a n t| < d ∧ |b n t| < d at ht
      have hsa : (a n t) ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs (a n t)]
        exact pow_le_pow_left₀ (abs_nonneg _) ht.1.le 2
      have hsb : (b n t) ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs (b n t)]
        exact pow_le_pow_left₀ (abs_nonneg _) ht.2.le 2
      refine ⟨hLp n t, (hvar n t).trans ?_⟩
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsa hK₁) (mul_le_mul_of_nonneg_left hsb hK₂)
    rw [heq]
    refine (heldOut_centered_tail α ν _ (Nat.pos_of_ne_zero hk) (F n) (hF n) G hG _ r hr hrow).trans ?_
    exact ((add_le_add hbad (le_refl c)).trans hn.le)

end OffPolicyDRL.CrossFit
end ConcentrationPacket

section TermProofPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

theorem _root_.solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : ℕ → Ω → S × A × ℝ × S) (hO : ∀ i, Measurable (O i)) (hind : iIndepFun O μ)
    (hlaw : ∀ i, HasLaw (O i) M.obsLaw μ)
    (L : Learners S A) (hL : L.IsMeasurable)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (h6a_w : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (h6a_S' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (j : Fin 2)
    (h6b_q : ∀ n ω x, 0 ≤ qhat L O j n ω x ∧ qhat L O j n ω x ≤ M.Rmax / (1 - M.γ))
    (h6b_w : ∀ n ω s, 0 ≤ what L O j n ω s ∧ what L O j n ω s ≤ Cw)
    (h6c_w : TendstoInMeasure μ (fun n ω => errW M L O j n ω) atTop (fun _ => 0))
    (h6c_q : TendstoInMeasure μ (fun n ω => errQ M L O j n ω) atTop (fun _ => 0)) :
    TendstoInMeasure μ
      (fun n ω => (√(foldSize (1 - j) n : ℝ))⁻¹ *
        ∑ k : Fin (foldSize (1 - j) n),
          (M.ψ (what L O j n ω) (qhat L O j n ω) (O (foldIdx (1 - j) n k) ω) -
            M.ψ M.w M.q (O (foldIdx (1 - j) n k) ω) -
            (∫ o, M.ψ (what L O j n ω) (qhat L O j n ω) o ∂M.obsLaw -
              ∫ o, M.ψ M.w M.q o ∂M.obsLaw)))
      atTop (fun _ => 0) := by
  letI : IsProbabilityMeasure M.obsLaw := frozen_obs_probability M hM
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  letI : IsMarkovKernel M.πb := hM.markov_πb
  let B := M.Rmax / (1 - M.γ)
  have hB : 0 ≤ B := div_nonneg hM.bounded.rmax_nonneg (sub_nonneg.mpr hM.γ_lt_one.le)
  let T (n : ℕ) := Fin (foldSize j n) → S × A × ℝ × S
  let W (n : ℕ) (t : T n) (s : S) := min Cw (max 0 (L.W j n t s))
  let Q (n : ℕ) (t : T n) (x : S × A) := min B (max 0 (L.Qh j n t x))
  have hW' (n : ℕ) : Measurable (Function.uncurry (W n)) :=
    measurable_const.min (measurable_const.max (hL.W j n))
  have hQ' (n : ℕ) : Measurable (Function.uncurry (Q n)) :=
    measurable_const.min (measurable_const.max (hL.Qh j n))
  have hWm (n : ℕ) (t : T n) : Measurable (W n t) :=
    (hW' n).comp (measurable_const.prodMk measurable_id)
  have hQm (n : ℕ) (t : T n) : Measurable (Q n t) :=
    (hQ' n).comp (measurable_const.prodMk measurable_id)
  have hWb (n : ℕ) (t : T n) (s : S) : 0 ≤ W n t s ∧ W n t s ≤ Cw :=
    ⟨le_min hCw.le (le_max_left _ _), min_le_left _ _⟩
  have hQb (n : ℕ) (t : T n) (x : S × A) : 0 ≤ Q n t x ∧ Q n t x ≤ B :=
    ⟨le_min hB (le_max_left _ _), min_le_left _ _⟩
  have hWsame (n : ℕ) (ω : Ω) : W n (foldData O j n ω) = what L O j n ω := by
    funext s
    change min Cw (max 0 (what L O j n ω s)) = what L O j n ω s
    rw [max_eq_right (h6b_w n ω s).1, min_eq_right (h6b_w n ω s).2]
  have hQsame (n : ℕ) (ω : Ω) : Q n (foldData O j n ω) = qhat L O j n ω := by
    funext x
    change min B (max 0 (qhat L O j n ω x)) = qhat L O j n ω x
    rw [max_eq_right (h6b_q n ω x).1, min_eq_right (h6b_q n ω x).2]
  have mw : Measurable M.w := (Measure.measurable_rnDeriv M.occ M.ν0b).ennreal_toReal
  have mq : Measurable M.q := frozen_true_q_measurable M hM
  let F (n : ℕ) (t : T n) (o : S × A × ℝ × S) := M.ψ (W n t) (Q n t) o - M.ψ M.w M.q o
  have hF (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    (frozenScore_jointMeasurable M hM (W n) (Q n) (hW' n) (hQ' n)).sub
      (frozenScore_jointMeasurable M hM (fun _ : T n => M.w) (fun _ : T n => M.q)
        (mw.comp measurable_snd) (mq.comp measurable_snd))
  have trueLp : MemLp (M.ψ M.w M.q) 2 M.obsLaw :=
    frozenScore_memLp M hM Cw Cη hCw.le hCη.le hη M.w M.q mw mq
      (h6a_w.mono (fun _ h => ⟨ENNReal.toReal_nonneg, h⟩)) (frozen_true_q_bounds M hM)
  have fitLp (n : ℕ) (t : T n) : MemLp (M.ψ (W n t) (Q n t)) 2 M.obsLaw :=
    frozenScore_memLp M hM Cw Cη hCw.le hCη.le hη (W n t) (Q n t) (hWm n t) (hQm n t)
      (Eventually.of_forall (hWb n t)) (hQb n t)
  let a (n : ℕ) (t : T n) := M.normS (fun s => W n t s - M.w s)
  let b (n : ℕ) (t : T n) := M.normSA (fun x => Q n t x - M.q x)
  have ha (n : ℕ) : Measurable (a n) := by
    have h : Measurable (fun p : T n × S => (W n p.1 p.2 - M.w p.2) ^ 2) :=
      ((hW' n).sub (mw.comp measurable_snd)).pow_const 2
    exact Real.continuous_sqrt.measurable.comp
      (h.stronglyMeasurable.integral_prod_right' (ν := M.ν0b)).measurable
  have hb (n : ℕ) : Measurable (b n) := by
    have h : Measurable (fun p : T n × (S × A) => (Q n p.1 p.2 - M.q p.2) ^ 2) :=
      ((hQ' n).sub (mq.comp measurable_snd)).pow_const 2
    exact Real.continuous_sqrt.measurable.comp
      (h.stronglyMeasurable.integral_prod_right' (ν := M.ν0b ⊗ₘ M.πb)).measurable
  have ea : (fun n ω => a n (foldData O j n ω)) = (fun n ω => errW M L O j n ω) := by
    funext n ω
    dsimp only [a, errW]
    rw [hWsame]
  have eb : (fun n ω => b n (foldData O j n ω)) = (fun n ω => errQ M L O j n ω) := by
    funext n ω
    dsimp only [b, errQ]
    rw [hQsame]
  let K₁ := 2 * (Cη * M.Rmax / (1 - M.γ)) ^ 2
  let K₂ := 2 * (Cw * Cη * (1 + M.γ * √(CS' * Cη))) ^ 2
  have hv (n : ℕ) (t : T n) : variance (F n t) M.obsLaw ≤ K₁ * (a n t) ^ 2 + K₂ * (b n t) ^ 2 :=
    replayedTerm28Variance M hM Cw CS' Cη hCw hCS' hCη h6a_w h6a_S' hη
      (W n t) (hWm n t) (hWb n t) (Q n t) (hQm n t) (hQb n t)
  have hmain := heldOut_convergesInMeasure M.obsLaw O hO hind hlaw j F a b hF ha hb
    (fun n t => (fitLp n t).sub trueLp) K₁ K₂ (by dsimp [K₁]; positivity) (by dsimp [K₂]; positivity)
    hv (ea.symm ▸ h6c_w) (eb.symm ▸ h6c_q)
  convert hmain using 1
  funext n ω
  have hi : (∫ o, F n (foldData O j n ω) o ∂M.obsLaw) =
      (∫ o, M.ψ (W n (foldData O j n ω)) (Q n (foldData O j n ω)) o ∂M.obsLaw) -
      ∫ o, M.ψ M.w M.q o ∂M.obsLaw :=
    integral_sub ((fitLp n _).integrable (by norm_num)) (trueLp.integrable (by norm_num))
  unfold centeredFold
  rw [hi]
  simp only [F, hWsame n ω, hQsame n ω]
  rfl

end OffPolicyDRL.CrossFit
end TermProofPacket
