-- Prove2me | solution 1 for Formalism.MainNotions.S.ev_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:30:12.380163+00:00
-- url     : https://prove2.me/submissions/3eb1eaa1-ddb2-4c3c-aa4c-3d86470ca48f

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
import Theorems.hex_65.hex_cf.Thm_P2M_Formalism_MainNotions_S_eps_pos__91bbda0ead34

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
include Fm
namespace Formalism.MainNotions.S
theorem _root_.solution (Y0 : ℝ) : ∃ x4 : ℝ, ∀ x ≥ x4, Y0 ≤ x ^ (eps / 8) :=
  Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by have := eps_pos' Fm; positivity : 0 < eps / 8)).eventually_ge_atTop Y0)
end Formalism.MainNotions.S
