-- Prove2me | Theorems.hex_40.hex_e5.Thm_P2M_GlobalTheory_T_hom_eq_zero_of_isConn_of_isEt__4899d0127ac7
-- name    : P2M_GlobalTheory_T_hom_eq_zero_of_isConn_of_isEt__4899d0127ac7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:42.51218+00:00
-- url     : https://prove2.me/theorems/40e5cd9b-5b42-50a3-86c0-fa2f7eb50ad5
-- title:
--   P2 M Global Theory T hom eq zero of is Conn of is Et  4899d0127ac7: P2 M Global Theory T hom eq zero of is Conn of is Et  4899d0127ac7
-- statement:
--   The P2 M Global Theory T hom eq zero of is Conn of is Et  4899d0127ac7 construction uses the P2 M Global Theory T hom eq zero of is Conn of is Et  4899d0127ac7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomEqZeroOfIsConnOfIsEtStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomEqZeroOfIsConnOfIsEtStatement.lean#L8-L9

import Mathlib
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_hom_eq_zero_of_isConn_of_isEt__4899d0127ac7 : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G H : PDivGroup p k), G.IsConn → H.IsEt → (∀ f : G ⟶ H, f = 0) ∧ ∀ f : H ⟶ G, f = 0 := by sorry

alias «GlobalTheory».«T».«hom_eq_zero_of_isConn_of_isEt'» := P2M_GlobalTheory_T_hom_eq_zero_of_isConn_of_isEt__4899d0127ac7
