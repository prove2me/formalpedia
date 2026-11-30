-- Prove2me | Theorems.hex_1e.hex_51.Thm_FactorialHypergraph_card_smallCofactorSet_le_sum
-- name    : FactorialHypergraph.card_smallCofactorSet_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:50.364813+00:00
-- url     : https://prove2.me/theorems/1e510a18-a037-52ca-bf58-1acded9304a1
-- title:
--   Factorial Hypergraph: card small Cofactor Set le sum
-- statement:
--   The Factorial Hypergraph construction uses the card small Cofactor Set le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Main.lean#L35-L82
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Main.lean#L35-L82

import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.card_smallCofactorSet_le_sum (α : ℝ) (L Y : ℕ)
    (hY : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (L : ℝ) ^ α → m ≤ Y) :
    (smallCofactorSet α L).card
      ≤ ∑ m ∈ Finset.Icc 1 Y, ∑ a ∈ (Finset.range m).filter (fun a => m ∣ fq a),
          ((Tset L m a).filter
            (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card := by sorry
