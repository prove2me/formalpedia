-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.inv_sub_one_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:56:44.73147+00:00
-- url     : https://prove2.me/submissions/17d44724-9d4c-40ba-a551-0d0c531e2f28

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {X u}
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (a : X.B.I.Gf) (y : VA X.B.I) :
    (X.B.I.fmat a⁻¹ - 1) *ᵥ y = -(X.B.I.fmat a⁻¹ *ᵥ ((X.B.I.fmat a - 1) *ᵥ y)) := by
  rw [mulVec_mulVec, Matrix.mul_sub, fmat_inv_mul, Matrix.mul_one, sub_mulVec, sub_mulVec, one_mulVec, neg_sub]
end Formalism.L2.SG.PoincareInHH.Cut
