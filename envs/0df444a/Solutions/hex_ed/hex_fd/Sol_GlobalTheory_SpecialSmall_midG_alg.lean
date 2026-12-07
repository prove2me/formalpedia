-- Prove2me | solution 1 for GlobalTheory.SpecialSmall.midG_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:05:48.133868+00:00
-- url     : https://prove2.me/submissions/efb57255-d4b4-4c6f-95d6-683c2f4cbba9

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_6a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamily
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.SpecialSmall
open Filter Real
namespace GlobalTheory.SpecialSmall
theorem _root_.solution (C f r m b l S t η large₂ P : ℝ) (hC : 0 ≤ C) (hf : 1 ≤ f) (hm : 1 ≤ m) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hl : 2 * r ≤ l) (hl0 : 0 < l) (hX : r * (S + t + η + large₂) ≤ m * b / 4)
    (hP : P * large₂ ≤ b / 4) :
    C * f * (r * (b / l + S + t + η + large₂) + m * b) + C * P * large₂ ≤ 2 * C * f * m * b := by
  have h1 : r * (b / l) ≤ b / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hl0 two_pos]; nlinarith
  have h2 : r * (b / l + S + t + η + large₂) ≤ m * b * (3 / 4) := by
    have : r * (b / l + S + t + η + large₂) = r * (b / l) + r * (S + t + η + large₂) := by ring
    nlinarith
  have hCf : 0 ≤ C * f := by positivity
  have h3 : C * f * (r * (b / l + S + t + η + large₂) + m * b) ≤ C * f * (m * b * (7 / 4)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCf
  have hfm : b / 4 ≤ f * m * b / 4 := by
    have : 1 ≤ f * m := by nlinarith
    have : b ≤ f * m * b := by nlinarith
    linarith
  have h4 : C * P * large₂ ≤ C * (f * m * b / 4) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hP.trans hfm) hC
  nlinarith
end GlobalTheory.SpecialSmall
