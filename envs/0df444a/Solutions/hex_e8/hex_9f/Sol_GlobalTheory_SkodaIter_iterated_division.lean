-- Prove2me | solution 1 for GlobalTheory.SkodaIter.iterated_division
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:08:09.53941+00:00
-- url     : https://prove2.me/submissions/35a0ed7e-36f2-4f31-b1be-97ff5e169f03

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_e8.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Theorems.hex_3b.hex_91.Thm_GlobalTheory_SkodaIter_good_sum
import Theorems.hex_11.hex_5b.Thm_GlobalTheory_SkodaIter_step
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ContDiff ENNReal
namespace GlobalTheory.SkodaIter
noncomputable section
variable {n : ℕ} {U : Set (V n)}
private theorem mul_prod_pow_eq_prod_pow_add_single {n : ℕ} {X : Type*} (s : Fin n → X → ℂ) (z : X) (β : Fin n → ℕ)
    (i : Fin n) : s i z * ∏ k, s k z ^ β k = ∏ k, s k z ^ (β + (Pi.single i 1 : Fin n → ℕ)) k := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, pow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]
private theorem sum_antidiagonal_tuple_add_single_eq_filter {n : ℕ} (m : ℕ) (i : Fin n) (f : (Fin n → ℕ) → ℂ) :
    ∑ β ∈ Finset.Nat.antidiagonalTuple n m, f (β + Pi.single i 1) =
      ∑ α ∈ (Finset.Nat.antidiagonalTuple n (m + 1)).filter (fun α => 0 < α i), f α := by
  have hle : ∀ α : Fin n → ℕ, 0 < α i → (Pi.single i 1 : Fin n → ℕ) ≤ α := by
    intro α hα j
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]; exact hα
    · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
  have hsum : ∑ j, (Pi.single i 1 : Fin n → ℕ) j = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj 1)
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  refine Finset.sum_nbij' (fun β => β + Pi.single i 1) (fun α => α - Pi.single i 1) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ ⊢
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, hβ]
    · simp only [Pi.add_apply, Pi.single_eq_same]; omega
  · intro α hα
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hα ⊢
    have key : ∑ j, (α - (Pi.single i 1 : Fin n → ℕ)) j + ∑ j, (Pi.single i 1 : Fin n → ℕ) j = ∑ j, α j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [← Pi.add_apply, tsub_add_cancel_of_le (hle α hα.2)])
    omega
  · intro β _
    exact add_tsub_cancel_right β _
  · intro α hα
    simp only [Finset.mem_coe, Finset.mem_filter] at hα
    exact tsub_add_cancel_of_le (hle α hα.2)
  · intro β _
    rfl
end
end GlobalTheory.SkodaIter
end

set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.SkodaIter
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace GlobalTheory.SkodaIter
theorem _root_.solution : ∀ (n : ℕ), 2 ≤ n → ∀ (U : Set (V n)), IsOpen U → IsPreconnected U →
    ∀ (s : Fin n → V n → ℂ) (k0 : Fin n), (∀ k, DifferentiableOn ℂ (s k) U) → (∃ z ∈ U, s k0 z ≠ 0) →
    (∃ S : EtaleStein n {z | z ∈ U ∧ s k0 z ≠ 0}, S.z = Subtype.val) →
    ∀ ph0 : V n → ℝ, ContDiffOn ℝ ∞ ph0 U →
    (∀ z ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => ((ph0 w : ℝ) : ℂ)) z ξ).re) →
    ∀ (a : ℕ) (F : V n → ℂ), DifferentiableOn ℂ F U →
    ∫⁻ z in U, ENNReal.ofReal (‖F z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-((a : ℝ) + n - 1 / 2)) * Real.exp (-ph0 z)) < ⊤ →
    ∃ H : (Fin n → ℕ) → V n → ℂ, (∀ α, DifferentiableOn ℂ (H α) U ∧
      ∫⁻ z in U, ENNReal.ofReal (‖H α z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-((n : ℝ) - 1 / 2)) * Real.exp (-ph0 z)) < ⊤) ∧
      ∀ z ∈ U, F z = ∑ α ∈ Finset.Nat.antidiagonalTuple n a, (∏ k, s k z ^ α k) * H α z := by
  intro n hn U hU hUc s k0 hs hz hS ph0 hph hl a
  obtain ⟨z0, hz0U, hz0⟩ := hz
  have hgn := HE.hgn_of hU hUc (hs k0) hz0U (fun hev => hz0 (Filter.EventuallyEq.eq_of_nhds hev))
  induction a with
  | zero =>
    intro F hF hI
    have e : ((0:ℕ):ℝ) + n - 1 / 2 = (n:ℝ) - 1 / 2 := by simp
    rw [e] at hI
    refine ⟨fun _ => F, fun _ => ⟨hF, hI⟩, ?_⟩
    intro z _
    simp [Finset.Nat.antidiagonalTuple_zero_right]
  | succ m ih =>
    intro F hF hI
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨h, hh, hdec⟩ := step (t := (m:ℝ) + n - 1 / 2) hn hU k0 hs hgn hS hph hl (by linarith) hF (by
      have e : (m:ℝ) + n - 1 / 2 + 1 = ((m + 1 : ℕ) : ℝ) + n - 1 / 2 := by push_cast; ring
      simp only [integrand]
      rw [e]
      exact hI)
    choose Hs hHs hHdec using fun i => ih (h i) (hh i).1 (hh i).2
    refine ⟨fun α z => ∑ i ∈ Finset.univ.filter (fun i => 0 < α i), Hs i (α - Pi.single i 1) z,
      fun α => good_sum hU hs hph.continuousOn ((n:ℝ) - 1 / 2) (fun i => Hs i (α - Pi.single i 1))
        (Finset.univ.filter (fun i => 0 < α i)) (fun i => hHs i _), ?_⟩
    intro z hz
    rw [hdec z hz]
    beta_reduce
    calc ∑ i, s i z * h i z
        = ∑ i, ∑ β ∈ Finset.Nat.antidiagonalTuple n m, (∏ k, s k z ^ (β + (Pi.single i 1 : Fin n → ℕ)) k) * Hs i β z := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hHdec i z hz, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun β _ => ?_)
          rw [← mul_assoc, mul_prod_pow_eq_prod_pow_add_single]
      _ = ∑ i, ∑ α ∈ (Finset.Nat.antidiagonalTuple n (m + 1)).filter (fun α => 0 < α i),
            (∏ k, s k z ^ α k) * Hs i (α - Pi.single i 1) z := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine Eq.trans ?_ (sum_antidiagonal_tuple_add_single_eq_filter m i _)
          refine Finset.sum_congr rfl (fun β _ => ?_)
          simp only [add_tsub_cancel_right]
      _ = ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
            (∏ k, s k z ^ α k) * ∑ i ∈ Finset.univ.filter (fun i => 0 < α i), Hs i (α - Pi.single i 1) z := by
          simp only [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by
            split_ifs <;> simp)
end GlobalTheory.SkodaIter
