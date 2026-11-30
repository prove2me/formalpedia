-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:34.881317+00:00
-- url     : https://prove2.me/submissions/5a3d32df-66bb-43aa-8a97-1192a7cffda8

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k Δ TTs Ct C N X4 LinearSubstitution : ℝ) (hk : 1 ≤ k) (hC : 1 ≤ C) (hCt : 1 ≤ Ct) (hN0 : 0 < N) (hN : N ≤ 10 * k)
    (hX4 : 1 ≤ X4) (hX5 : 1 ≤ LinearSubstitution) (hK : 4000 * Ct ^ 2 * C ^ 2 ≤ k)
    (hΔ : X4 ^ 2 * LinearSubstitution ^ 2 * k ^ 4 ≤ Δ) (hT : X4 * LinearSubstitution ^ 2 * k ≤ TTs) :
    0 < Δ / 2 - 5 / 2 ∧ N ^ 3 ≤ Δ / 2 ∧ C * Real.pi * N / (Δ / 2 - 5 / 2) ≤ 1 ∧
    LinearSubstitution ≤ Real.sqrt (Δ / (X4 ^ 2 * N ^ 3)) / (Ct * C * 1) ∧
    LinearSubstitution ≤ (Δ / 2 - 5 / 2) / (Real.pi * Ct * C ^ 2 * 1 * X4 * N) ∧
    LinearSubstitution ≤ Real.sqrt (TTs / (Real.pi * Ct * C * 1 * X4)) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hCt2 : Ct ≤ Ct ^ 2 := le_self_pow₀ hCt (by norm_num)
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
  have h1C2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have h1Ct2 : 1 ≤ Ct ^ 2 := one_le_pow₀ hCt
  set Q := Ct ^ 2 * C ^ 2 with hQ
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le h1Ct2 h1C2
  have hQk : Q ≤ k / 4000 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 4000 * Ct ^ 2 * C ^ 2 = Q * 4000 := by rw [hQ]; ring
    linarith
  have hk4000 : 4000 ≤ k := by
    have := le_trans hQ1 hQk
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  set W := X4 ^ 2 * LinearSubstitution ^ 2 with hW
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX4) (one_le_pow₀ hX5)
  have hk0 : 0 < k := by linarith
  have hk24 : k ^ 2 ≤ k ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have hk14 : k ≤ k ^ 4 := le_self_pow₀ hk (by norm_num)
  have hk4 : k ^ 4 ≤ W * k ^ 4 := le_mul_of_one_le_left (by positivity) hW1
  have hWk2 : W * k ^ 2 ≤ W * k ^ 4 := mul_le_mul_of_nonneg_left hk24 (by linarith)
  have hI4 : W * k ^ 4 / 4 ≤ Δ / 2 - 5 / 2 := by linarith
  have hI : 0 < Δ / 2 - 5 / 2 := by linarith
  have hN3 : N ^ 3 ≤ 1000 * k ^ 3 := by
    have := pow_le_pow_left₀ hN0.le hN 3
    calc N ^ 3 ≤ (10 * k) ^ 3 := this
      _ = 1000 * k ^ 3 := by ring
  have hk34 : 4000 * k ^ 3 ≤ k ^ 4 := by
    have : k ^ 4 = k * k ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hk4000 (by positivity)
  have q2 : LinearSubstitution * (Real.pi * Ct * C ^ 2 * 1 * X4 * N) ≤ Δ / 2 - 5 / 2 := by
    have hXX : X4 * LinearSubstitution ≤ W := mul_le_mul (le_self_pow₀ hX4 (by norm_num)) (le_self_pow₀ hX5 (by norm_num))
      (by linarith) (by positivity)
    have hCC : Ct * C ^ 2 ≤ k / 4000 := le_trans (mul_le_mul_of_nonneg_right hCt2 (by positivity)) hQk
    have hin : Real.pi * (Ct * C ^ 2) * N ≤ 4 * (k / 4000) * (10 * k) :=
      mul_le_mul (mul_le_mul hpi4 hCC (by positivity) (by norm_num)) hN hN0.le (by positivity)
    calc LinearSubstitution * (Real.pi * Ct * C ^ 2 * 1 * X4 * N) = (X4 * LinearSubstitution) * (Real.pi * (Ct * C ^ 2) * N) := by ring
      _ ≤ W * (4 * (k / 4000) * (10 * k)) := mul_le_mul hXX hin (by positivity) (by linarith)
      _ = W * k ^ 2 / 100 := by ring
      _ ≤ Δ / 2 - 5 / 2 := by
        have : 0 ≤ W * k ^ 2 := by positivity
        linarith
  refine ⟨hI, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hI]
    refine le_trans ?_ q2
    have h1 : C * Real.pi * N = 1 * (Real.pi * 1 * C * 1 * 1 * N) := by ring
    rw [h1]
    have : Real.pi * 1 * C * 1 * 1 * N ≤ Real.pi * Ct * C ^ 2 * 1 * X4 * N := by gcongr
    exact mul_le_mul hX5 this (by positivity) (by linarith)
  · rw [le_div_iff₀ (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    calc (LinearSubstitution * (Ct * C * 1)) ^ 2 * (X4 ^ 2 * N ^ 3) = W * (Q * N ^ 3) := by rw [hW, hQ]; ring
      _ ≤ W * ((k / 4000) * (1000 * k ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hQk hN3 (by positivity) (by positivity)) (by linarith)
      _ = W * k ^ 4 / 4 := by ring
      _ ≤ Δ := by
        have : 0 ≤ W * k ^ 4 := by positivity
        linarith
  · rw [le_div_iff₀ (by positivity)]
    exact q2
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have hCC : Ct * C ≤ k / 4000 := le_trans (mul_le_mul hCt2 hC2 (by linarith) (by positivity)) hQk
    calc LinearSubstitution ^ 2 * (Real.pi * Ct * C * 1 * X4) = (X4 * LinearSubstitution ^ 2) * (Real.pi * (Ct * C)) := by ring
      _ ≤ (X4 * LinearSubstitution ^ 2) * (4 * (k / 4000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpi4 hCC (by positivity) (by norm_num)) (by positivity)
      _ ≤ X4 * LinearSubstitution ^ 2 * k := by
        have : 0 ≤ X4 * LinearSubstitution ^ 2 := by positivity
        nlinarith
      _ ≤ TTs := hT
end Formalism.MainNotions.BridgeLemma
