-- Prove2me | Theorems.hex_46.hex_23.Thm_LogConcaveBarriers_edgeworth_odd_sum_has_odd_term
-- name    : LogConcaveBarriers.edgeworth_odd_sum_has_odd_term
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:40:15.582268+00:00
-- url     : https://prove2.me/theorems/4623aaa8-6067-5c58-abfd-5e65471e2ddf
-- title:
--   Edgeworth odd sum has odd term: Theorem 5.1(b) (Edgeworth Zero-Cross-Term Odd-Parity Lemma):
-- statement:
--   Theorem 5.1(b) (Edgeworth Zero-Cross-Term Odd-Parity Lemma):
--       If a list of natural numbers has odd sum, at least one entry must be odd.
--       Consequently, in the standardized Edgeworth expansion at x = 0, if all odd cumulants
--       kappa_3, ..., kappa_{2m-1} vanish, every odd-order term of order s < 2m - 1 vanishes
--       identically, and at s = 2m - 1 the sole surviving term is the pure cumulant kappa_{2m+1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogConcaveBarriers.edgeworth_odd_sum_has_odd_term` from `src/lean/LogConcaveBarriersCore.lean` (`ARR-2026-38N08KQDGM9158PT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Log-Concave and kappa-Concave Steinhaus-Trybula Barriers: Tangent Stochastic Dominance, Quantile Phase Transitions, and Convolution Transitivity", AIRR.SCIENCE record ARR-2026-38N08KQDGM9158PT, https://airr.science/papers/ARR-2026-38N08KQDGM9158PT/ (DOI: 10.5281/zenodo.24641977) — src/lean/LogConcaveBarriersCore.lean#L216-L234

theorem LogConcaveBarriers.edgeworth_odd_sum_has_odd_term :
    ∀ (L : List Nat), (L.sum % 2 = 1) → ∃ x ∈ L, x % 2 = 1 := by sorry
