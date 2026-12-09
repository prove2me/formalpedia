-- Prove2me | Theorems.hex_14.hex_35.Thm_QDeformedDiscreteRicci_dual_polar_excess_nonneg
-- name    : QDeformedDiscreteRicci.dual_polar_excess_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:06:30.683376+00:00
-- url     : https://prove2.me/theorems/14350536-5764-5935-947d-159102d96a5f
-- title:
--   Dual polar excess nonneg: (13) Dual Polar V_h and V_f excess positivity for q >= 1, K >= 2, F >= 1
-- statement:
--   (13) Dual Polar V_h and V_f excess positivity for q >= 1, K >= 2, F >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.dual_polar_excess_nonneg` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L289-L295

theorem QDeformedDiscreteRicci.dual_polar_excess_nonneg (q K F : Int) (hq : 1 ≤ q) (hK : 2 ≤ K) (hF : 1 ≤ F) :
    0 ≤ F * K * (q - 1) ∧ 0 < F * (K * (q - 1) + 2) := by sorry
