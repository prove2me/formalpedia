-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.MaxIdealPoint.val_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:36.861233+00:00
-- url     : https://prove2.me/submissions/715cd0e8-b1e4-409a-9712-4bffdc2ba018

import Mathlib
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Definitions.hex_ed.hex_3b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable {F : FormalGroup 𝒪}
open GroundTheory.Arith.Abelian.MaxIdealPoint
namespace GroundTheory.Arith.Abelian.MaxIdealPoint
theorem _root_.solution (x : MaxIdealPoint F) :
    (-x).val = psEvalAt (GroundTheory.LocalField.FormalGroup.inv F : MvPowerSeries Unit 𝒪) fun _ => x.val :=
  rfl
end GroundTheory.Arith.Abelian.MaxIdealPoint
