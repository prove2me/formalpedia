-- Prove2me | solution 1 for Formalism.L2.Th1.B.GCob.wprime_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:19.385321+00:00
-- url     : https://prove2.me/submissions/54b98a84-5f7d-4a65-9769-b94b25765c22

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_24.hex_d9.Thm_Formalism_L2_Th1_B_GCob_subst_dz_wOf
import Theorems.hex_ec.hex_2e.Thm_Formalism_L2_Th1_B_GCob_wl_mul_g
import Theorems.hex_2a.hex_8e.Thm_Formalism_L2_Th1_B_GCob_constantCoeff_gT
import Theorems.hex_39.hex_e8.Thm_Formalism_L2_Th1_B_GCob_thT_mul
import Theorems.hex_b2.hex_76.Thm_Formalism_ELL_FormalGroupCubeJets_step1
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_2f.hex_c6.Thm_Formalism_L2_Th1_B_Fs_X_ne_zero
import Theorems.hex_1f.hex_a5.Thm_Formalism_L2_Th1_B_Jets_step1
import Theorems.hex_96.hex_39.Thm_Formalism_L2_Th1_B_ne_zero_of_constantCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)
open PowerSeries
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.GCob
theorem _root_.solution {c0 a1 a3 xT yT : K} {P l ep : PowerSeries K} (hl : constantCoeff l = 0)
    (hl0 : l ≠ 0) (hep : constantCoeff ep = 1)
    (hcv : X ^ 2 * (1 + l ^ 2 * subst l P) = l ^ 2 * (ep + C c0 * X ^ 2))
    (h3 : X ^ 3 * (-2 + l ^ 3 * subst l (dz P)) =
      l ^ 3 * (-2 * ep + C a1 * X * ep + C a3 * X ^ 3))
    (hT : 2 * yT + a1 * xT + a3 = 0) :
    X * subst l (dz (wOf (xT + c0) P)) =
      subst l (wOf (xT + c0) P) * (2 * thT ep xT yT - C a1 * X) := by
  have hWg := wl_mul_g (xT := xT) hl hl0 hcv
  have hth := thT_mul xT yT hep
  have hZ := subst_dz_wOf (xT + c0) P hl
  have hg0 : gT ep xT ≠ 0 :=
    ne_zero_of_constantCoeff (by rw [constantCoeff_gT xT hep]; exact one_ne_zero)
  have hT' : 2 * (C yT : PowerSeries K) + C a1 * C xT + C a3 = 0 := by
    simp only [← map_ofNat (C (R := K)), ← map_mul, ← map_add]; rw [hT, map_zero]
  rw [map_add] at hZ
  generalize subst l (dz (wOf (xT + c0) P)) = W' at hZ ⊢
  generalize subst l (wOf (xT + c0) P) = W at hWg ⊢
  generalize subst l (dz P) = B at hZ h3
  generalize subst l P = A at hZ hcv
  generalize thT ep xT yT = th at hth ⊢
  have hXZ : X ^ 2 * (1 + l ^ 2 * A - (C xT + C c0) * l ^ 2) = l ^ 2 * gT ep xT := by
    unfold gT; linear_combination hcv
  have hXZ2 : (X ^ 2 * (1 + l ^ 2 * A - (C xT + C c0) * l ^ 2)) ^ 2 = (l ^ 2 * gT ep xT) ^ 2 := by
    rw [hXZ]
  have step1 : W' * gT ep xT ^ 2 = X * (2 * ep - C a1 * X * ep - C a3 * X ^ 3) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hl0) (pow_ne_zero 3 (PowerSeries.X_ne_zero (R := K))))
    linear_combination -X ^ 3 * W' * hXZ2 + X ^ 7 * hZ - X ^ 4 * l * h3
  apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
  simp only [gT] at hWg hth step1 ⊢
  linear_combination X * step1 -
    (2 * th * (ep - C xT * X ^ 2) - C a1 * X * (ep - C xT * X ^ 2)) * hWg - 2 * X ^ 2 * hth -
    X ^ 5 * hT'
end Formalism.L2.Th1.B.GCob
