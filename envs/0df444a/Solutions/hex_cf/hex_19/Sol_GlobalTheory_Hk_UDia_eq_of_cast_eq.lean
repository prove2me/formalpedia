-- Prove2me | solution 1 for GlobalTheory.Hk.UDia.eq_of_cast_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:59.334253+00:00
-- url     : https://prove2.me/submissions/ee68c7c9-c307-43f1-9cc2-87cbe2403b44

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.UDia
namespace GlobalTheory.Hk.UDia
theorem _root_.solution {q : ℕ} {i i' : ℕ} (hi : i < q) (hi' : i' < q)
    (h : (i : ZMod q) = (i' : ZMod q)) : i = i' := by
  haveI : NeZero q := ⟨by omega⟩
  rw [← ZMod.val_cast_of_lt hi, ← ZMod.val_cast_of_lt hi', h]
end GlobalTheory.Hk.UDia
