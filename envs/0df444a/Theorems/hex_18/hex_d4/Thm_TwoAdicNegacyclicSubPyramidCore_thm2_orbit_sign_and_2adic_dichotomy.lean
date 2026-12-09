-- Prove2me | Theorems.hex_18.hex_d4.Thm_TwoAdicNegacyclicSubPyramidCore_thm2_orbit_sign_and_2adic_dichotomy
-- name    : TwoAdicNegacyclicSubPyramidCore.thm2_orbit_sign_and_2adic_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:56:34.650306+00:00
-- url     : https://prove2.me/theorems/18d40a13-d4c7-5aef-8ddd-8a830d149a32
-- title:
--   Thm2 orbit sign and 2adic dichotomy: Theorem 2: Universal orbit-closing sign and 2-adic dichotomy for N_q^{(h)}
-- statement:
--   Theorem 2: Universal orbit-closing sign and 2-adic dichotomy for N_q^{(h)}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoAdicNegacyclicSubPyramidCore.thm2_orbit_sign_and_2adic_dichotomy` from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` (`ARR-2026-792TMPAHVB8D4T6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean#L194-L240

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem TwoAdicNegacyclicSubPyramidCore.thm2_orbit_sign_and_2adic_dichotomy (k q : Nat) :
    let h := k - 1
    let g := Nat.gcd (q + 1) h
    let m := (q + 1) / g
    let d := h / g
    (m * g = q + 1 ∧ d * g = h ∧ m * h = (q + 1) * d) ∧
    (k % 2 = 0 → closingFactor (m * k) = 0 ∧ couplingResidue (m * k) = 0) ∧
    (k % 2 = 1 →
      (closingFactor (m * k) = 0 ↔ m % 2 = 0) ∧
      (closingFactor (m * k) = 2 ↔ m % 2 = 1) ∧
      (m % 2 = 0 → 2 * ((m / 2) * g) = q + 1)) := by sorry
