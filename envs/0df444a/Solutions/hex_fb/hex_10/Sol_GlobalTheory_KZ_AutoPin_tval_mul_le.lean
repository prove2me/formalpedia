-- Prove2me | solution 1 for GlobalTheory.KZ.AutoPin.tval_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:36:29.900082+00:00
-- url     : https://prove2.me/submissions/45ba8668-03c9-4de5-88b8-ee1584ec3e15

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_53.hex_18.Thm_P2M_GlobalTheory_KZ_AutoPin_norm_sub_le_max__7d087a9cd190
import Theorems.hex_21.hex_78.Thm_GlobalTheory_KZ_AutoPin_norm_eval_le
import Theorems.hex_ca.hex_d0.Thm_GlobalTheory_KZ_AutoPin_tval_eq_eval
import Theorems.hex_4d.hex_a6.Thm_GlobalTheory_KZ_AutoPin_norm_coeff_trunc_le
import Theorems.hex_e2.hex_fe.Thm_Formalism_ELL_FormalGroupPointsParam_norm_eval_le
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_04.hex_39.Thm_Formalism_LT_TorsProof_norm_eval_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f2.hex_2e.Thm_GlobalTheory_HasTriangularWeightPoly_norm_eval_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d5.hex_52.Thm_P2M_Formalism_FG_CongrVAux_norm_sub_le_max__2892e70044d6
import Theorems.hex_41.hex_3c.Thm_P2M_Formalism_LT_CongrP_norm_sub_le_max__70c360a457a8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
namespace GlobalTheory.KZ.AutoPin
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P Q : PowerSeries (Qbar l)) (N : ℕ) (z : Qbar l) (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hQ : ∀ n, ‖Q.coeff n‖ ≤ 1) (hz : ‖z - 1‖ ≤ 1) :
    ‖tval (P * Q) N z - tval P N z * tval Q N z‖ ≤ ‖(z - 1) ^ N‖ := by
  rw [tval_eq_eval, tval_eq_eval, tval_eq_eval, ← Polynomial.eval_mul, ← Polynomial.eval_sub, norm_pow]
  refine norm_eval_le _ N _ hz (fun n => ?_) (fun n hn => ?_)
  · rw [Polynomial.coeff_sub]
    refine le_trans (norm_sub_le_max' _ _) (max_le (norm_coeff_trunc_le _ _ (fun n => ?_) n) ?_)
    · rw [PowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
      rw [norm_mul]; exact mul_le_one₀ (hP _) (norm_nonneg _) (hQ _)
    · rw [Polynomial.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (norm_coeff_trunc_le _ _ hP _) (norm_nonneg _) (norm_coeff_trunc_le _ _ hQ _)
  · rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hn, PowerSeries.coeff_mul, Polynomial.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega), if_pos (by omega)]
end GlobalTheory.KZ.AutoPin
