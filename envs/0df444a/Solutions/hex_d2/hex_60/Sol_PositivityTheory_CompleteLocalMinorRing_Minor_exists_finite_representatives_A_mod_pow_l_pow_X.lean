-- Prove2me | solution 1 for PositivityTheory.CompleteLocalMinorRing.Minor.exists_finite_representatives_A_mod_pow_l_pow_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:33.223661+00:00
-- url     : https://prove2.me/submissions/35e014a9-a33d-4762-ba03-c65bad210d1f

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Theorems.hex_06.hex_20.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_C_mem_A
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
variable (O K)
namespace PositivityTheory.CompleteLocalMinorRing.Minor
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (n m : ℕ) :
    ∃ T : Set K⟦X⟧, T.Finite ∧ (∀ t ∈ T, t ∈ A O K) ∧ ∀ f ∈ A O K, ∃ t ∈ T, ∃ g ∈ A O K,
      ∃ h ∈ A O K, f = t + (l : K⟦X⟧) ^ n * g + X ^ m * h := by
  have : ProperSpace K := FiniteDimensional.proper ℚ_[l] K
  have hl : (l : K) ^ n ≠ 0 := pow_ne_zero _ (l_ne_zero l)
  obtain ⟨T0, hT0, hT0f, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : K) 1)
    (norm_pos_iff.2 hl)
  have hX : (X : K⟦X⟧) ∈ A O K := HasU.X_mem
  induction m with
  | zero =>
    refine ⟨{0}, Set.finite_singleton _, by simp, fun f hf => ⟨0, rfl, 0, zero_mem _, f, hf, by simp⟩⟩
  | succ m ih =>
    obtain ⟨T, hTf, hTA, hT⟩ := ih
    refine ⟨Set.image2 (fun t c => t + X ^ m * C c) T T0, hTf.image2 _ hT0f, ?_, fun f hf => ?_⟩
    · rintro _ ⟨t, ht, c, hc, rfl⟩
      exact add_mem (hTA t ht) (mul_mem (pow_mem hX _) (C_mem_A (mem_closedBall_zero_iff.1 (hT0 hc))))
    · obtain ⟨t, ht, g, hg, h, hh, rfl⟩ := hT f hf
      have h0 : constantCoeff h ∈ Metric.closedBall (0 : K) 1 := by
        rw [mem_closedBall_zero_iff, ← coeff_zero_eq_constantCoeff_apply]
        exact hh 0
      obtain ⟨c, hc, hc'⟩ := Set.mem_iUnion₂.1 (hcov h0)
      rw [mem_ball_iff_norm] at hc'
      refine ⟨_, ⟨t, ht, c, hc, rfl⟩, g + X ^ m * C ((constantCoeff h - c) / (l : K) ^ n),
        add_mem hg (mul_mem (pow_mem hX _) (C_mem_A ?_)), PowerSeries.mk fun p => coeff (p + 1) h,
        fun p => by rw [coeff_mk]; exact hh _, ?_⟩
      · rw [norm_div]
        exact div_le_one_of_le₀ hc'.le (norm_nonneg _)
      · have h1 := eq_X_mul_shift_add_const h
        have h2 : (l : K⟦X⟧) ^ n * C ((constantCoeff h - c) / (l : K) ^ n) =
            C (constantCoeff h) - C c := by
          rw [← map_natCast (C (R := K)), ← map_pow, ← map_mul, mul_div_cancel₀ _ hl, map_sub]
        linear_combination X ^ m * h1 - X ^ m * h2
end PositivityTheory.CompleteLocalMinorRing.Minor
