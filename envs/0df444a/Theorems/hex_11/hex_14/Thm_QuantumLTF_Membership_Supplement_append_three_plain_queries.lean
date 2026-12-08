-- Prove2me | Theorems.hex_11.hex_14.Thm_QuantumLTF_Membership_Supplement_append_three_plain_queries
-- name    : QuantumLTF.Membership.Supplement.append_three_plain_queries
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:09:33.293854+00:00
-- url     : https://prove2.me/theorems/1114d52d-3f7e-5d9f-a55e-93e26f710c76
-- title:
--   Append three unconditional forward oracle calls
-- statement:
--   On a fixed physical register, append three calls to the same oracle on three supplied wire embeddings after any elementary gate circuit. The gate count stays equal to that of the elementary circuit, and the query count is three. Each call is uncontrolled and forward. The overall operator is the chronological product of the three embedded oracle operators and the original circuit operator.
-- source:
--   Physical circuit auxiliary for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Theorems 5.6 and 5.8

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Matrix

theorem QuantumLTF.Membership.Supplement.append_three_plain_queries {S : Set Gate} {m q : ℕ}
    (C : Circuit S m) (e : Fin 3 → Fin q ↪ Fin m) :
    ∃ V : OracleCircuit S (fun _ : Fin 1 => q) m,
      Uncontrolled V ∧ ForwardOnly V ∧ V.queryCount 0 = 3 ∧ V.gateCount = C.size ∧
      ∀ U : Matrix (Qubits q) (Qubits q) ℂ,
        V.unitary (fun _ => U) =
          embedOp U (e 2) * embedOp U (e 1) * embedOp U (e 0) * C.unitary := by sorry
