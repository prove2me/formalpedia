-- Prove2me | Theorems.hex_39.hex_f7.Thm_UnitaryMultFiniteFree_thm05_curvature_trichotomy_S1
-- name    : UnitaryMultFiniteFree.thm05_curvature_trichotomy_S1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:10:43.311325+00:00
-- url     : https://prove2.me/theorems/39f79771-b6f6-5ff7-b7df-92d4744ccdf0
-- title:
--   Thm05 curvature trichotomy S1: ! ### Theorem 5-6: Exact n=2 Curvature Trichotomy (S^1 vs R vs R_+)
-- statement:
--   ! ### Theorem 5-6: Exact n=2 Curvature Trichotomy (S^1 vs R vs R_+)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnitaryMultFiniteFree.thm05_curvature_trichotomy_S1` from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L111-L125

theorem UnitaryMultFiniteFree.thm05_curvature_trichotomy_S1 (sA cA sB cB : Int)
    (hA : sA + cA = 1) (hB : sB + cB = 1) :
    (1 - cA * cB) - (sA * cB + cA * sB) = sA * sB := by sorry
