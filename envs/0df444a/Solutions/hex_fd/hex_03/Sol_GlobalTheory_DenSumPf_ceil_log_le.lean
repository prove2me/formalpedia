-- Prove2me | solution 1 for GlobalTheory.DenSumPf.ceil_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:20:49.482422+00:00
-- url     : https://prove2.me/submissions/30d3e5e9-e28b-4674-ae53-3c59e707ad9a

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_c8.hex_37.Thm_GlobalTheory_DenSumPf_toricBetaDenominatorBound_div_twelve_eq
import Theorems.hex_86.hex_cc.Thm_GlobalTheory_DenSumPf_n_vp_nonneg
import Theorems.hex_ca.hex_ed.Thm_GlobalTheory_DenSumPf_n_vp_log_le
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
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
theorem _root_.solution (d s : ℕ) (κ : I → ℕ) (𝔣 : Ideal (GlobalTheory.CMVal.OF E)) (z : ClassGroup (GlobalTheory.CMVal.OF E) → ℚ) (l : ℕ)
    {Λ : ℝ} (hl : 0 ≤ Real.log l) (hcΛ : c_vp 𝔣 l * Real.log l ≤ Λ) (hlΛ : Real.log l ≤ Λ) (ha : a0 𝔣 l ≤ 2) :
    ((⌈betaBound_vp d s κ 𝔣 z l / 12⌉₊ : ℕ) : ℝ) * Real.log l ≤ (cE_vp l z : ℝ) * Real.log l +
      (((2 * s * Fintype.card I : ℕ) : ℝ) + 5 * (Formalism.PairingDivisionLocalBalance.absK κ : ℝ) + 2 * (Formalism.PairingDivisionLocalBalance.wtM (2 * s) κ : ℝ) + 1) * Λ := by
  have hΛ : 0 ≤ Λ := hl.trans hlΛ
  have hn0 := n_vp_nonneg d s κ 𝔣 l
  have hn := n_vp_log_le d s κ 𝔣 l hl hcΛ hlΛ
  rw [toricBetaDenominatorBound_div_twelve_eq, add_comm, Nat.ceil_add_natCast hn0]
  have h1 := Nat.ceil_lt_add_one hn0
  have ha' : (a0 𝔣 l : ℝ) ≤ 2 := by exact_mod_cast ha
  have hM : (0 : ℝ) ≤ Formalism.PairingDivisionLocalBalance.wtM (2 * s) κ := by positivity
  push_cast at hn ⊢
  have h2 : ((⌈n_vp d s κ 𝔣 l⌉₊ : ℕ) : ℝ) * Real.log l ≤ (n_vp d s κ 𝔣 l + 1) * Real.log l :=
    mul_le_mul_of_nonneg_right h1.le hl
  have h3 : (Formalism.PairingDivisionLocalBalance.wtM (2 * s) κ : ℝ) * a0 𝔣 l * Real.log l ≤ 2 * (Formalism.PairingDivisionLocalBalance.wtM (2 * s) κ : ℝ) * Λ := by
    have : (a0 𝔣 l : ℝ) * Real.log l ≤ 2 * Λ := by nlinarith [mul_le_mul_of_nonneg_right ha' hl]
    nlinarith [mul_le_mul_of_nonneg_left this hM]
  nlinarith
end GlobalTheory.DenSumPf
