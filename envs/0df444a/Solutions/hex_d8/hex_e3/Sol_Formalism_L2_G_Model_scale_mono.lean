-- Prove2me | solution 1 for Formalism.L2.G.Model.scale_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:53:32.110869+00:00
-- url     : https://prove2.me/submissions/f0a53251-ef70-4e81-8680-66226eab86c1

import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
import Definitions.hex_60.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSide

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {O Kf X Y : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X] [Module O X]
  [IsScalarTower O Kf X] [AddCommGroup Y] [Module Kf Y] [Module O Y] [IsScalarTower O Kf Y]
namespace Formalism.L2.G.Model
theorem _root_.solution (a : Kf) {A B : Submodule O X} (h : A ≤ B) : scale a A ≤ scale a B := by
  unfold scale
  exact Submodule.map_mono h
end Formalism.L2.G.Model
