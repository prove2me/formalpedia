-- Prove2me | solution 1 for P2M_GlobalTheory_FiniteKilled_isUnit_of_basicOpen_eq_top__258cecb41d4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:33:18.890938+00:00
-- url     : https://prove2.me/submissions/2b2206a6-c7cf-48f2-b54e-c975972a2dfe

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.FiniteKilled
namespace GlobalTheory.FiniteKilled
theorem _root_.solution (X : Scheme.{0}) (r : Γ(X, ⊤)) (h : X.basicOpen r = ⊤) : IsUnit r := by
  have hu := X.toRingedSpace.isUnit_res_basicOpen r
  have := hu.map (X.presheaf.map (homOfLE h.ge).op).hom
  have e : ∀ y, (X.presheaf.map (homOfLE h.ge).op).hom
      ((X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom y) = y := by
    intro y
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rw [show (homOfLE (X.basicOpen_le r)).op ≫ (homOfLE h.ge).op = 𝟙 (Opposite.op (⊤ : X.Opens)) from
      Quiver.Hom.unop_inj (Subsingleton.elim _ _), CategoryTheory.Functor.map_id]
    rfl
  exact (e r) ▸ this
end GlobalTheory.FiniteKilled
