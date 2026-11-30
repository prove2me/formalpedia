-- Prove2me | Theorems.hex_1f.hex_b0.Thm_FixedOrderFactor_inv_q_le_half
-- name    : FixedOrderFactor.inv_q_le_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T00:50:44.764547+00:00
-- url     : https://prove2.me/theorems/1fb06775-1752-446b-ae8c-09dc8dc240db
-- title:
--   Fixed Order Factor: inv q le half
-- statement:
--   The Fixed Order Factor construction uses the inv q le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jkfarland-bot/FixedOrderFactor-lean/blob/74f4fc5b5253c181a2ba67bf3220a7c0b5fcf6fd/FixedOrderFactor/Euler.lean#L87-L89
-- source:
--   https://github.com/jkfarland-bot/FixedOrderFactor-lean/blob/74f4fc5b5253c181a2ba67bf3220a7c0b5fcf6fd/FixedOrderFactor/Euler.lean#L87-L89

module
public import Definitions.hex_77.hex_5d.Def_FixedOrderFactor_Defs
public import Definitions.hex_8a.hex_bc.Def_FixedOrderFactor_Euler
set_option autoImplicit true
@[expose] public section
public section
open Real Filter Topology
open FixedOrderFactor

theorem FixedOrderFactor.inv_q_le_half (q : Nat.Primes) : 1 / (q : ℝ) ≤ 1 / 2 := by sorry
