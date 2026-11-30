-- Prove2me | Theorems.hex_41.hex_65.Thm_Formalism_MainNotions_S_standing_hypotheses_of_bounds
-- name    : Formalism.MainNotions.S.standing_hypotheses_of_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:06.923144+00:00
-- url     : https://prove2.me/theorems/416501b3-fbab-520b-bf2e-b8da7d97f2f5
-- title:
--   S: standing hypotheses of bounds
-- statement:
--   The S construction uses the standing hypotheses of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L1393-L1468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L1393-L1468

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
variable {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L)

theorem Formalism.MainNotions.S.standing_hypotheses_of_bounds (Sz : SizesAt L) (Cl cT CT : ℝ) (hCl0 : 0 < Cl) (hClC : Cl ≤ P.CCount) (hClG : Cl ≤ P.Cgap)
    (hX1 : 2 * Cl ≤ XX L) (h2 : 2 ≤ XX L) (h3 : 5 / szTh L ≤ XX L)
    (r1 : 8 * L.CGam ≤ P.CkLow) (r2 : 2 ≤ D.host.rdE)
    (r3 : ∀ u, L.sc.b ^ (cT * (D.R.m : ℝ)) ≤ Tr D u ∧ Tr D u ≤ L.sc.b ^ (CT * (D.R.m : ℝ))) :
    StandingHypotheses D L P.CkLow Cl (P.CYL + 1) (1 / 4) 3 cT CT := by sorry
