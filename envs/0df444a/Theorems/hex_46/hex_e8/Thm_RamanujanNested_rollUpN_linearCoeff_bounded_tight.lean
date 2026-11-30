-- Prove2me | Theorems.hex_46.hex_e8.Thm_RamanujanNested_rollUpN_linearCoeff_bounded_tight
-- name    : RamanujanNested.rollUpN_linearCoeff_bounded_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:01:33.989135+00:00
-- url     : https://prove2.me/theorems/46e8feb5-4a88-4a77-b20f-b705d3882b55
-- title:
--   Ramanujan Nested: roll Up N linear Coeff bounded tight
-- statement:
--   **Moving-ceiling boundedness, tight shift, any root order.**
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTightNthRoot.lean#L28-L89
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTightNthRoot.lean#L28-L89

module
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_2b.hex_ad.Def_RamanujanNested_LinearChainTightNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUpN_linearCoeff_bounded_tight (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d : ℕ) (m N T : ℝ), 0 < m → m ≤ 1 → 2 * m ≤ N → 0 ≤ T → T ≤ N + tightShift m →
      0 ≤ rollUpN n (linearCoeff m N) T d ∧
        rollUpN n (linearCoeff m N) T d ≤ N + tightShift m := by sorry
