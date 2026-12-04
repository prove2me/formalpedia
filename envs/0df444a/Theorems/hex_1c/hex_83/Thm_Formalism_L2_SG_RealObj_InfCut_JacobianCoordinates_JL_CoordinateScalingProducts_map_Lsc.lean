-- Prove2me | Theorems.hex_1c.hex_83.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_CoordinateScalingProducts_map_Lsc
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.map_Lsc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:01.943992+00:00
-- url     : https://prove2.me/theorems/1c833860-e4de-542b-9aa5-ee460a818bf6
-- title:
--   Coordinate Scaling Products: map Lsc
-- statement:
--   The Coordinate Scaling Products construction uses the map Lsc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProdIccRange.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProdIccRange.lean#L120-L134

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.map_Lsc {r : ℕ} {sc : ℝ} (hsc : 0 < sc) :
    (volume : Measure (Fin r → ℂ)).map (Lsc r sc hsc) = ENNReal.ofReal (nrm r sc)⁻¹ • volume := by sorry
