-- Prove2me | solution 1 for GlobalTheory.TwistCoset.qEq_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:55:58.936139+00:00
-- url     : https://prove2.me/submissions/dc49b2ec-3d6a-4f92-8d27-2ff6dfc7d33a

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_bd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterion
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_db.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxCosetNormGe
import Theorems.hex_e6.hex_12.Thm_GlobalTheory_TwistCoset_qEq_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (hq : ∀ a b, N.QEq (q a * q b) (q (a + b))) (a : La) (e : ℕ) : N.QEq (q a ^ e) (q (e • a)) := by
  have E := N.qEq_equivalence l
  induction e with
  | zero => rw [pow_zero, zero_smul]; exact E.symm (qEq_zero hq)
  | succ e ih => rw [pow_succ, succ_nsmul]; exact E.trans (TateInh.qEq_mul N ih (E.refl _)) (hq _ _)
end GlobalTheory.TwistCoset
