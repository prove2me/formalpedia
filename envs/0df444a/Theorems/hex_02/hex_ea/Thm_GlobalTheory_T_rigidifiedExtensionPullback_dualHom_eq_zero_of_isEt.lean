-- Prove2me | Theorems.hex_02.hex_ea.Thm_GlobalTheory_T_rigidifiedExtensionPullback_dualHom_eq_zero_of_isEt
-- name    : GlobalTheory.T.rigidifiedExtensionPullback_dualHom_eq_zero_of_isEt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:30:36.786975+00:00
-- url     : https://prove2.me/theorems/02eae372-2a4e-5512-af20-44c6d736db5a
-- title:
--   T: rigidified Extension Pullback dual Hom eq zero of is Et
-- statement:
--   The T construction uses the rigidified Extension Pullback dual Hom eq zero of is Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackDualHomEqZeroOfIsEtStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackDualHomEqZeroOfIsEtStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackDualHomEqZeroOfIsEt
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_ef.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackDualHomEqZeroOfIsEtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rigidifiedExtensionPullback_dualHom_eq_zero_of_isEt : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G H : PDivGroup p k) (f : G ⟶ H), G.IsEt → H.IsEt → rigExtMap f = 0 → rigExtMap (dualHom G H f) = 0 := by sorry
