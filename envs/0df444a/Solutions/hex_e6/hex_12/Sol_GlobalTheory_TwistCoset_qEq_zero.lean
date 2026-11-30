-- Prove2me | solution 1 for GlobalTheory.TwistCoset.qEq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:51:50.100181+00:00
-- url     : https://prove2.me/submissions/8086885a-8a8d-4c23-9997-2ad1ac1dfe3d

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_bd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterion
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_db.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxCosetNormGe
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Ex
open scoped BigOperators
open GlobalTheory GlobalTheory.TwistCoset
variable {O : Type} [CommRing O] {N : NumD O} {k : ℕ} {β : N.Form k} {u r : Oˣ} {l : ℕ}
variable {La : Type} [AddCommGroup La] {q : La → N.QT l}
namespace GlobalTheory.TwistCoset
theorem _root_.solution (hq : ∀ a b, N.QEq (q a * q b) (q (a + b))) : N.QEq (q 0) 1 := by
  have := TateInh.qEq_mul N (hq 0 0) ((N.qEq_equivalence l).refl (q 0)⁻¹)
  rwa [add_zero, mul_inv_cancel_right, mul_inv_cancel] at this
end GlobalTheory.TwistCoset
