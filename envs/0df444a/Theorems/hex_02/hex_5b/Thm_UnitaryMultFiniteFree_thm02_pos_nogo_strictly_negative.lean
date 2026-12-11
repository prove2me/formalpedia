-- Prove2me | Theorems.hex_02.hex_5b.Thm_UnitaryMultFiniteFree_thm02_pos_nogo_strictly_negative
-- name    : UnitaryMultFiniteFree.thm02_pos_nogo_strictly_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:11:48.139954+00:00
-- url     : https://prove2.me/theorems/025bc843-7b50-5ff5-bf76-6add2b94fa35
-- title:
--   Thm02 pos nogo strictly negative (ARR-2026-58BTC6TXED819AXF)
-- statement:
--   Formalized theorem `UnitaryMultFiniteFree.thm02_pos_nogo_strictly_negative` from **Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, and Unitary Stam for n in {2, 3, 4}** (`ARR-2026-58BTC6TXED819AXF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L70-L82

theorem UnitaryMultFiniteFree.thm02_pos_nogo_strictly_negative (n a1 a2 b1 b2 : Int)
    (hn : 2 ≤ n) (ha : a2 < a1 * a1) (hb : b2 < b1 * b1) :
    n * (n - 1) * ((a1 * a1 * (b1 * b1) - a2 * b2)
      - b1 * b1 * (a1 * a1 - a2)
      - a1 * a1 * (b1 * b1 - b2)) < 0 := by sorry
