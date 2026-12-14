-- Prove2me | solution 1 for ImpactCopula.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-12-14T20:01:14.379566+00:00
-- url     : https://prove2.me/submissions/e4017268-938c-4e10-b344-86c96ab05c86
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_30.hex_4e.Thm_ImpactCopula_remark_1
import Theorems.hex_61.hex_1c.Thm_ImpactCopula_eq_A73
import Theorems.hex_05.hex_6e.Thm_ImpactCopula_eq_A76
import Theorems.hex_8b.hex_04.Thm_ImpactCopula_proposition_A9
import Theorems.hex_b1.hex_89.Thm_ImpactCopula_top_term_law
import Theorems.hex_1d.hex_0e.Thm_ImpactCopula_eq_A82_ae_zero
import Theorems.hex_0b.hex_a7.Thm_ImpactCopula_copula_eq_on_rbar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory ImpactCopula

private theorem impact_forward (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (C : ℝ → ℝ → ℝ) (hC : IsCopulaOf C μ) (hLI : IsLinearlyInterpolating C μ)
    (N : ℕ) (hN : 1 ≤ N) :
    IdentDistrib
      (fun s : Fin N → ℝ × ℝ =>
        ImpactInvesting.Portfolio.inducedOrderStat (fun i => (s i).1) (fun i => (s i).2))
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => fun i =>
        mixture C μ (ImpactInvesting.Portfolio.orderStat p.1 i) (p.2 i))
      (Measure.pi fun _ : Fin N => μ) (unifPair N) := by
  obtain ⟨E, hE, hmix⟩ := eq_A73 μ C hC hLI
  have h := eq_A76 μ C hC hLI N hN
  refine h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_)
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let P := Measure.pi (fun _ : Fin N => ν)
  have hsingle : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 ∧ x ∉ E := by
    have havoid : ∀ᵐ x ∂volume, x ∉ E := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hE
    exact (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae havoid)
  have hall : ∀ᵐ x ∂P, ∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1 ∧ x i ∉ E := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => ν) i).ae hsingle
  -- Each sorted coordinate equals one of the finitely many original coordinates.
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae hall,
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae hall] with p hp hq
  funext i
  obtain ⟨hu, he⟩ := hp (Tuple.sort p.1 i)
  exact hmix _ hu he _ (hq i).1

private theorem impact_moment (C D : ℝ → ℝ → ℝ)
    (hC : ActuarialValuation.coIsCopula C) (hD : ActuarialValuation.coIsCopula D)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (h : (∫ u in (0 : ℝ)..1, mpdd D u v * (((n+1 : ℕ) : ℝ) * u ^ n)) =
      ∫ u in (0 : ℝ)..1, mpdd C u v * (((n+1 : ℕ) : ℝ) * u ^ n)) :
    (∫ u in (0 : ℝ)..1, (mpdd D u v - mpdd C u v) * u ^ n) = 0 := by
  have hint (F : ℝ → ℝ → ℝ) (hF : ActuarialValuation.coIsCopula F) :
      IntervalIntegrable (fun u => mpdd F u v * u ^ n) volume 0 1 := by
    have hr := remark_1 F hF
    have hi : IntervalIntegrable (fun u => mpdd F u v) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) volume :=
        integrableOn_const isCompact_Icc.measure_lt_top.ne
      refine Integrable.mono' hc (hr.2 v hv).1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hm := (hr.1 u hu).1
      have hlo := hm (show (-1 : ℝ) ≤ v by linarith [hv.1])
      have hhi := hm hv.2
      have h0 : mpdd F u (-1) = 0 := by norm_num [mpdd]
      have h1 : mpdd F u 1 = 1 := by norm_num [mpdd]
      rw [h0] at hlo
      rw [h1] at hhi
      simpa only [Real.norm_eq_abs, abs_of_nonneg hlo] using hhi
    exact hi.mul_continuousOn (continuous_id.pow n).continuousOn
  simp only [mul_left_comm _ ((↑(n + 1 : ℕ)) : ℝ), intervalIntegral.integral_const_mul] at h
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hint D hD) (hint C hC)]
  exact sub_eq_zero.mpr (mul_left_cancel₀ hn h)


theorem solution (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (C : ℝ → ℝ → ℝ)
    (hC : IsCopulaOf C μ) :
    (∀ N : ℕ, 1 ≤ N →
      IdentDistrib
        (fun s : Fin N → ℝ × ℝ =>
          ImpactInvesting.Portfolio.inducedOrderStat (fun i => (s i).1) (fun i => (s i).2))
        (fun p : (Fin N → ℝ) × (Fin N → ℝ) => fun i =>
          mixture C μ (ImpactInvesting.Portfolio.orderStat p.1 i) (p.2 i))
        (Measure.pi fun _ : Fin N => μ) (unifPair N)) ↔
      IsLinearlyInterpolating C μ := by
  refine ⟨?_, fun hLI => impact_forward μ C hC hLI⟩
  intro hrep
  obtain ⟨D, hD, hLI⟩ := (proposition_A9 μ).1
  -- The last rank in a sample of size n + 1 detects the n-th moment.
  have heq : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ rbarTheta μ, D a v = C a v := by
    apply copula_eq_on_rbar μ C D hC hD
    intro y
    apply eq_A82_ae_zero μ C D hC.1 hD.1 y
    intro n
    have hv : cdfTheta μ y ∈ Set.Icc (0 : ℝ) 1 := by
      unfold cdfTheta RiskFunctionals.StochDominance.distributionFunction
      have := Measure.isProbabilityMeasure_map (μ := μ) measurable_snd.aemeasurable
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
    apply impact_moment C D hC.1 hD.1 (cdfTheta μ y) hv n
    have hn : 1 ≤ n + 1 := Nat.succ_pos n
    have hvec := (impact_forward μ D hD hLI (n + 1) hn).symm.trans (hrep (n + 1) hn)
    have ht := hvec.comp (measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)))
    have hp := congrArg ENNReal.toReal (ht.measure_mem_eq (measurableSet_Iic (a := y)))
    exact (top_term_law μ D hD.1 (n + 1) hn y).symm.trans
      (hp.trans (top_term_law μ C hC.1 (n + 1) hn y))
  -- Both endpoints of every gap lie in the unit interval.
  have hmono : Monotone (cdfX μ) := by
    intro x y hxy
    unfold cdfX RiskFunctionals.StochDominance.distributionFunction
    exact measureReal_mono (Set.Iic_subset_Iic.mpr hxy)
  have hunit (x : ℝ) : cdfX μ x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold cdfX RiskFunctionals.StochDominance.distributionFunction
    have := Measure.isProbabilityMeasure_map (μ := μ) measurable_fst.aemeasurable
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  intro d hd u hu v hv
  have hl : Function.leftLim (cdfX μ) d ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hunit (d - 1)).1.trans (hmono.le_leftLim (sub_lt_self d zero_lt_one)),
     (hmono.leftLim_le le_rfl).trans (hunit d).2⟩
  have hi : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hl.1.trans hu.1.le, hu.2.le.trans (hunit d).2⟩
  rw [← heq u hi v hv, ← heq _ hl v hv, ← heq _ (hunit d) v hv]
  exact hLI d hd u hu v hv

