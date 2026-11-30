-- Prove2me | Theorems.hex_47.hex_15.Thm_RamanujanNested_linearRadicalN_converges_general
-- name    : RamanujanNested.linearRadicalN_converges_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:17:00.22387+00:00
-- url     : https://prove2.me/theorems/47150c06-d62f-44ad-b547-fe81e1e9d8c4
-- title:
--   Ramanujan Nested: linear Radical N converges general
-- statement:
--   **Existence of a limit for EVERY positive slope, at any root order.**
--   Generalizes `linearRadical_converges_general` (`LinearChainGeneral.lean`,
--   root order `2`) to every root order at once.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneralNthRoot.lean#L85-L103
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneralNthRoot.lean#L85-L103

module
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_98.hex_65.Def_RamanujanNested_LinearChainGeneralNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.linearRadicalN_converges_general {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m)
    (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (fun d => rollUpN n (linearCoeff m N) 1 d) atTop (𝓝 L) ∧ L ≤ N + 1 := by sorry
