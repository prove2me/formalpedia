-- Prove2me | Theorems.hex_46.hex_24.Thm_RamanujanNested_chain_satisfies_recursion
-- name    : RamanujanNested.chain_satisfies_recursion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:44.469847+00:00
-- url     : https://prove2.me/theorems/46241a77-ddc2-432c-9e08-fb31e2aa7b16
-- title:
--   Ramanujan Nested: chain satisfies recursion
-- statement:
--   **Algorithm 3, the identity chain.** The closed form `R_k = N+k-1` satisfies
--   the recursion `R_k = √(1 + (N+k-2)·R_{k+1})` for every `N ≥ 2` and every `k`
--   (the algebraic identity underneath, `(m-1)² = 1 + (m-2)·m` with `m = N+k`,
--   holds unconditionally in `k`; only `N ≥ 2` is needed so that `N+k-1 ≥ 0` and the
--   square root can be inverted). In particular (`k = 1`) this gives `R_1 = N`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChain.lean#L37-L50
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChain.lean#L37-L50

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.chain_satisfies_recursion (N k : ℕ) (hN : 2 ≤ N) :
    chainClosedForm N k =
      Real.sqrt (1 + ((N : ℝ) + (k : ℝ) - 2) * chainClosedForm N (k + 1)) := by sorry
