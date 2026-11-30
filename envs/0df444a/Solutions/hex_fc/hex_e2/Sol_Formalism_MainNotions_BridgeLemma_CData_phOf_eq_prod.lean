-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.CData.phOf_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:03:38.878194+00:00
-- url     : https://prove2.me/submissions/b21ba32d-c23d-4100-9249-5ccc1e4ebce6

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution (g : X.I.Ginf) :
    phOf X.I X.σ X.w g = ∏ v, phLoc (X.I.ε v) (X.σ v) (X.w v) (g v) := by
  unfold phOf phLoc fdegAll
  rw [Finset.prod_mul_distrib]
  congr 1
  · push_cast; rfl
  · exact map_prod (starRingEnd ℂ) _ _
end Formalism.MainNotions.BridgeLemma.CData
