-- Prove2me | solution 1 for PI.SSE.sigmaStarEx_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:38:58.149261+00:00
-- url     : https://prove2.me/submissions/6649e68f-5430-4c89-b4dd-025ba0e513eb

import Mathlib
import Definitions.hex_6f.hex_e2.Def_Formalism_PeriodIntegrals_LatDefs
import Definitions.hex_5b.hex_3b.Def_Formalism_PeriodIntegrals_SigmaStarEx
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_AreaLat
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_0a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaDerivNe
import Definitions.hex_8a.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Development
import Theorems.hex_fe.hex_a6.Thm_PI_SSE_sigmaStarEx_of
import Theorems.hex_f0.hex_31.Thm_area_lattice_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex Classical
open PI PI.SSE
namespace PI.SSE
theorem _root_.solution (ha : ThetaA) (hb : ThetaDerivNe) (hr : ReduceBasis)
    (hn : GenEqOf) (hl : LatExt) : PI.SigmaStarEx :=
  sigmaStarEx_of hr (hn ha hb) hl area_lattice_formula
end PI.SSE
