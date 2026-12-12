-- Prove2me | Theorems.hex_03.hex_03.Thm_OV82_fermat_ballot_mod2_obstruction
-- name    : OV82.fermat_ballot_mod2_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:39:36.071649+00:00
-- url     : https://prove2.me/theorems/03031b70-2fd9-523d-a8f7-6cb73a4d9411
-- title:
--   Fermat ballot mod2 obstruction: Theorem 4.1(b)(ii) (Universal Fermat-Type Mod-2 Obstruction for `n = 2^a + 1`, `a ≥ 2`):
-- statement:
--   Theorem 4.1(b)(ii) (Universal Fermat-Type Mod-2 Obstruction for `n = 2^a + 1`, `a ≥ 2`):
--   For every `a ≥ 2` and every `{0, 1}`-valued half-spectrum `g`,
--   if `ballotSum (2^(a-1)) g = 0` then `g 0 = g 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.fermat_ballot_mod2_obstruction` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1207-L1285

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.fermat_ballot_mod2_obstruction (a : Nat) (ha : a ≥ 2) (g : Nat → Int)
    (hg0 : g 0 = 0 ∨ g 0 = 1) (hg1 : g 1 = 0 ∨ g 1 = 1)
    (hbal : ballotSum (2 ^ (a - 1)) g = 0) :
    g 0 = g 1 := by sorry
