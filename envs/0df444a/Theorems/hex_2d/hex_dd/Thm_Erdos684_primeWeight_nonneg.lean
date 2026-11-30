-- Prove2me | Theorems.hex_2d.hex_dd.Thm_Erdos684_primeWeight_nonneg
-- name    : Erdos684.primeWeight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T15:29:59.299914+00:00
-- url     : https://prove2.me/theorems/2dddf407-d202-48a2-b35c-6457eb0660ba
-- title:
--   Erdos684: prime Weight nonneg
-- statement:
--   The Erdos684 construction uses the prime Weight nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/AItoBit/erdos-684-elementary-bounds/blob/a59cf65171b19dc7785b767d3b88ad8ef754f3eb/Erdos684/Averaging.lean#L34-L38
-- source:
--   https://github.com/AItoBit/erdos-684-elementary-bounds/blob/a59cf65171b19dc7785b767d3b88ad8ef754f3eb/Erdos684/Averaging.lean#L34-L38

module
public import Definitions.hex_51.hex_e6.Def_Erdos684_Finite
public import Definitions.hex_73.hex_ba.Def_Erdos684_BadPrimes
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Definitions.hex_f4.hex_7c.Def_Erdos684_Averaging
set_option autoImplicit false
@[expose] public section
public section
open Finset Real
open Erdos684

theorem Erdos684.primeWeight_nonneg (n k p : ℕ) (hp : p.Prime) : 0 ≤ primeWeight n k p := by sorry
