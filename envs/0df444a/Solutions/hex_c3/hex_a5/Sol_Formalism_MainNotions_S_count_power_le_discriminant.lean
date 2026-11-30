-- Prove2me | solution 1 for Formalism.MainNotions.S.count_power_le_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:46:37.034258+00:00
-- url     : https://prove2.me/submissions/f248b305-0d9c-4c8f-9ea6-77ffce75d30c

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_1f.hex_fa.Thm_Formalism_MainNotions_S_one_le_f
import Theorems.hex_51.hex_47.Thm_Formalism_MainNotions_S_one_lt_scL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
include P
namespace Formalism.MainNotions.S
theorem _root_.solution (Cl : ℝ) (hCl0 : 0 < Cl) (hClC : Cl ≤ P.CCount) :
    ((D.R.k : ℝ) * D.R.f * L.sc.L) ^ Cl ≤ (D.s.Del : ℝ) := by
  have hk5 := five_le_k (D := D)
  have hf1 := one_le_f (D := D)
  have hL1 := one_lt_scL L
  have hkN : (D.R.k : ℝ) ≤ D.R.N D.R.m := by
    have : D.R.k ≤ D.R.N D.R.m := by unfold Ranks.N; omega
    exact_mod_cast this
  have h1 : 1 ≤ (D.R.k : ℝ) * D.R.f * L.sc.L := by
    have : 1 ≤ (D.R.k : ℝ) * D.R.f := by nlinarith
    nlinarith
  have h2 : (D.R.k : ℝ) * D.R.f * L.sc.L ≤ (D.R.N D.R.m : ℝ) * D.R.f * L.sc.L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_right hkN (by linarith)
  calc ((D.R.k : ℝ) * D.R.f * L.sc.L) ^ Cl ≤ ((D.R.N D.R.m : ℝ) * D.R.f * L.sc.L) ^ Cl :=
        Real.rpow_le_rpow (by linarith) h2 hCl0.le
    _ ≤ ((D.R.N D.R.m : ℝ) * D.R.f * L.sc.L) ^ P.CCount :=
        Real.rpow_le_rpow_of_exponent_le (le_trans h1 h2) hClC
    _ ≤ _ := P.Del_count
end Formalism.MainNotions.S
