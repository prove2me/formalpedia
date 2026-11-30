-- Prove2me | solution 1 for Formalism.MainNotions.S.half_le_CTu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:53.806027+00:00
-- url     : https://prove2.me/submissions/1ce4c65f-15a9-4300-8ee6-0390c9b4fb0a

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
import Theorems.hex_79.hex_34.Thm_Formalism_MainNotions_S_two_le_scb
import Theorems.hex_8b.hex_84.Thm_Formalism_MainNotions_S_tuWin_of
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt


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
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.S
theorem _root_.solution (h : TuSize Fm) : 1 / 2 ≤ Fm.CTu := by
  obtain ⟨x0, H⟩ := h
  obtain ⟨x0, hx0, -, -, ⟨i⟩⟩ := Fm.toFamCore.exists_pt x0
  obtain ⟨a, b⟩ := H x0 hx0 i
  obtain ⟨c, d⟩ := tuWin_of (Fm.L x0 i) Fm.CTu a b (Fm.D x0 i).u₀
  have hb1 : 1 < (Fm.L x0 i).sc.b := lt_of_lt_of_le one_lt_two (two_le_scb _)
  have e := (Real.rpow_le_rpow_left_iff hb1).1 (le_trans c d)
  have hm : (0 : ℝ) < (Fm.D x0 i).R.m := by
    have := (Fm.D x0 i).R.two_le_m
    exact_mod_cast (by omega : 0 < (Fm.D x0 i).R.m)
  exact le_of_mul_le_mul_right e hm
end Formalism.MainNotions.S
