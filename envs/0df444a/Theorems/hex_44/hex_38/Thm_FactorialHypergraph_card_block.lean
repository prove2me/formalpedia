-- Prove2me | Theorems.hex_44.hex_38.Thm_FactorialHypergraph_card_block
-- name    : FactorialHypergraph.card_block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:48.88413+00:00
-- url     : https://prove2.me/theorems/44381e81-97e6-44db-842b-7c60154bc40b
-- title:
--   Factorial Hypergraph: card block
-- statement:
--   Splitting an interval into `q` full periods and a remainder.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L262-L282
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L262-L282

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_block (d r : ℕ) (hd : 0 < d) (hr : r < d) (q : ℕ) : ∀ u s : ℕ,
    ((Finset.Ico u (u + (d * q + s))).filter (fun t => t % d = r)).card
      = q + ((Finset.Ico (u + d * q) (u + d * q + s)).filter (fun t => t % d = r)).card := by sorry
