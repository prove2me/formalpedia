-- Prove2me | Theorems.hex_0a.hex_d0.Thm_UnitaryMultFiniteFree_thm06_curvature_trichotomy_Rpos
-- name    : UnitaryMultFiniteFree.thm06_curvature_trichotomy_Rpos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:10:49.705049+00:00
-- url     : https://prove2.me/theorems/0ad07af6-b391-5efb-8346-a3b163b51f14
-- title:
--   Thm06 curvature trichotomy Rpos (ARR-2026-58BTC6TXED819AXF)
-- statement:
--   Formalized theorem `UnitaryMultFiniteFree.thm06_curvature_trichotomy_Rpos` from **Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, and Unitary Stam for n in {2, 3, 4}** (`ARR-2026-58BTC6TXED819AXF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L127-L141

theorem UnitaryMultFiniteFree.thm06_curvature_trichotomy_Rpos (sA cA sB cB : Int)
    (hA : cA - sA = 1) (hB : cB - sB = 1) :
    (cA * cB - 1) - (sA * cB + cA * sB) = -(sA * sB) := by sorry
