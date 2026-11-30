-- Prove2me | Theorems.hex_1b.hex_76.Thm_RamanujanNested_linearCoeff_bounded_tight
-- name    : RamanujanNested.linearCoeff_bounded_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:58:19.072344+00:00
-- url     : https://prove2.me/theorems/1b76c8b7-2714-4451-a0fc-806a9be499d6
-- title:
--   Ramanujan Nested: linear Coeff bounded tight
-- statement:
--   Specialized to the canonical seed `T = 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L157-L162
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L157-L162

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.linearCoeff_bounded_tight {m N : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hN : 2 * m ≤ N)
    (d : ℕ) :
    0 ≤ truncRadical (linearCoeff m N) d ∧
      truncRadical (linearCoeff m N) d ≤ N + tightShift m := by sorry
