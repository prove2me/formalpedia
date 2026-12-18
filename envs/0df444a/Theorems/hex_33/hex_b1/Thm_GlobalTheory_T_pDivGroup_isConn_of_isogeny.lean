-- Prove2me | Theorems.hex_33.hex_b1.Thm_GlobalTheory_T_pDivGroup_isConn_of_isogeny
-- name    : GlobalTheory.T.pDivGroup_isConn_of_isogeny
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:25:21.241428+00:00
-- url     : https://prove2.me/theorems/33b17db8-0a0c-50b2-a8fb-2d270f630609
-- title:
--   T: p Div Group is Conn of isogeny
-- statement:
--   The T construction uses the p Div Group is Conn of isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIsConnOfIsogenyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIsConnOfIsogenyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_33.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsConnOfIsogeny
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_48.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsConnOfIsogenyStatement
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

theorem GlobalTheory.T.pDivGroup_isConn_of_isogeny : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (G H : PDivGroup p k) (q : G ⟶ H), IsIsog q → G.IsConn → H.IsConn := by sorry
