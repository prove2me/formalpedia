-- Prove2me | Theorems.hex_42.hex_70.Thm_FactorialHypergraph_exists_base
-- name    : FactorialHypergraph.exists_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:48.835963+00:00
-- url     : https://prove2.me/theorems/42706003-fab0-5a91-aabc-4f046efacffe
-- title:
--   Factorial Hypergraph: exists base
-- statement:
--   In any residue class modulo `P > 0` there is a representative just above a given
--   threshold `c`, namely inside `(c, c + 2P]`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L60-L70
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L60-L70

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}

theorem FactorialHypergraph.exists_base {c P : ℕ} (hP : 0 < P) (r : ℕ) :
    ∃ base : ℕ, c < base ∧ base ≤ c + 2 * P ∧ base % P = r % P := by sorry
