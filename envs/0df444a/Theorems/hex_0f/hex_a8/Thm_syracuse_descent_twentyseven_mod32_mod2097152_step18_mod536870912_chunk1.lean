-- Prove2me | Theorems.hex_0f.hex_a8.Thm_syracuse_descent_twentyseven_mod32_mod2097152_step18_mod536870912_chunk1
-- name    : syracuse_descent_twentyseven_mod32_mod2097152_step18_mod536870912_chunk1
-- status  : Proved
-- author  : @Siyuan Chen
-- created : 2026-11-23T16:27:48.970653+00:00
-- url     : https://prove2.me/theorems/0fa857de-ab31-4799-9356-cd25972fcd4a
-- title:
--   Uniform 18-step Syracuse descent, chunk 1 of 13 modulo $2^{29}$
-- statement:
--   For every natural number $n$ whose residue modulo $2^{29}$ lies in the list `syrStep18Chunk1`, the Syracuse map descends in 18 accelerated steps: $$T^{18}(n) < n .$$ The class certificate replays 17 exact rows and a truncated terminal row inside the budget $29$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_9f.hex_20.Def_syrStep18Chunk1
set_option maxRecDepth 16384

theorem syracuse_descent_twentyseven_mod32_mod2097152_step18_mod536870912_chunk1 (n : ℕ)
    (h : n % 536870912 ∈ syrStep18Chunk1) :
    syracuseStep^[18] n < n := by sorry
