-- Prove2me | solution 1 for GlobalTheory.TwistCoset.qEq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:12.867042+00:00
-- url     : https://prove2.me/submissions/e1ccebba-56c1-4931-a31e-3cac4d2ca088

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_bd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterion
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_db.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxCosetNormGe
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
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
theorem _root_.solution {a b : N.QT l} (h : N.QEq a b) (e : ℕ) : N.QEq (a ^ e) (b ^ e) := by
  induction e with
  | zero => rw [pow_zero, pow_zero]; exact (N.qEq_equivalence l).refl _
  | succ e ih => rw [pow_succ, pow_succ]; exact TateInh.qEq_mul N ih h
end GlobalTheory.TwistCoset
