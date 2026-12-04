-- Prove2me | solution 1 for PositivityTheory.Sph.IntM.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:07:34.232198+00:00
-- url     : https://prove2.me/submissions/d34e0e0b-fc30-4ca3-ac70-dffc2fbf2ce6

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_8e.hex_34.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsVBallSubset
import Definitions.hex_2d.hex_b5.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsIsUnitAddMul
import Definitions.hex_35.hex_69.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LattEq
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k]
namespace PositivityTheory.Sph
namespace IntM
theorem _root_.solution {m p : Type} {Z Z' : Matrix m p k} (h : IntM Z) (h' : IntM Z') : IntM (Z - Z') :=
  fun i j => sub_mem (h i j) (h' i j)
end IntM
end PositivityTheory.Sph
