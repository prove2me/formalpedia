-- Prove2me | solution 1 for GlobalTheory.DenSumPf.n_vp_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:39:26.757382+00:00
-- url     : https://prove2.me/submissions/de8e7919-8574-4c3d-9db0-4b25618ff83e

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_51.hex_7b.Thm_GlobalTheory_DenSumPf_linear_combination_log_bound_real_inequality
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
namespace GlobalTheory.DenSumPf
theorem _root_.solution (d s : ℕ) (κ : I → ℕ) (𝔣 : Ideal (GlobalTheory.CMVal.OF E)) (l : ℕ) {Λ : ℝ} (hl : 0 ≤ Real.log l)
    (hcΛ : c_vp 𝔣 l * Real.log l ≤ Λ) (hlΛ : Real.log l ≤ Λ) :
    n_vp d s κ 𝔣 l * Real.log l ≤ (((2 * s * Fintype.card I : ℕ) : ℝ) + 5 * (Formalism.PairingDivisionLocalBalance.absK κ : ℝ)) * Λ := by
  have hΛ : 0 ≤ Λ := hl.trans hlΛ
  unfold n_vp
  by_cases h : c_vp 𝔣 l = 0
  · rw [if_pos h, zero_mul]; positivity
  · rw [if_neg h]
    unfold Formalism.PairingDivisionLocalBalance.nl
    exact linear_combination_log_bound_real_inequality _ _ _ _ _ _ (by positivity) (by positivity) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) hl hcΛ hlΛ
end GlobalTheory.DenSumPf
