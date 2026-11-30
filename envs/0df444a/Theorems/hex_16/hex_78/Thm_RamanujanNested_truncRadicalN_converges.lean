-- Prove2me | Theorems.hex_16.hex_78.Thm_RamanujanNested_truncRadicalN_converges
-- name    : RamanujanNested.truncRadicalN_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:32.49118+00:00
-- url     : https://prove2.me/theorems/1678769f-8f46-4157-84d2-1ff3287c07cb
-- title:
--   Ramanujan Nested: trunc Radical N converges
-- statement:
--   **Convergence, general root order.** For any root order `n ≥ 2` and any
--   coefficient sequence with `0 ≤ a_k ≤ A`, the n-th-root truncated radical
--   (canonical seed `1`) converges to a finite real limit as depth `→ ∞` — the
--   `n = 2` conclusion of `Convergence.lean`, generalized to arbitrary `n`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L191-L200
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L191-L200

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.truncRadicalN_converges {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 ≤ A)
    (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ A) :
    ∃ L : ℝ, Tendsto (fun N => rollUpN n a 1 N) atTop (𝓝 L) := by sorry
