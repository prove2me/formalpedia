-- Prove2me | Theorems.hex_2b.hex_54.Thm_ExactSignedHermitianBrouwer_cross_block_pointwise_dominance
-- name    : ExactSignedHermitianBrouwer.cross_block_pointwise_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:03:51.955609+00:00
-- url     : https://prove2.me/theorems/2b5476f2-150f-5041-9e39-cf2ff0a30a65
-- title:
--   Cross block pointwise dominance: Universal pointwise cross-block dominance inequality at threshold `delta = 1/4`
-- statement:
--   Universal pointwise cross-block dominance inequality at threshold `delta = 1/4`
--       (cleared of common denominator `D > 0` and row slack `q > 0`):
--       for all `D > 0`, `0 < q` with `2 q <= D`, `0 <= 4 p <= D`, and `x : Int`,
--         `D q (max(p - q + 2 x, 0) - max(p - q, 0) - min(q, p)) + 2 q^2 p <= 2 D x^2`.
--       Dividing by `D q` gives `(p - q + 2x)_+ - (p - q)_+ - (min(q,p) - 2qp) <= 2 x^2 / q`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.cross_block_pointwise_dominance` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L87-L194

theorem ExactSignedHermitianBrouwer.cross_block_pointwise_dominance (D q p x : Int)
    (hD : 0 < D) (hq0 : 0 < q) (hq : 2 * q <= D) (hp0 : 0 <= p) (hp : 4 * p <= D) :
    D * q * (max (p - q + 2 * x) 0 - max (p - q) 0 - min q p) + 2 * q * q * p <=
      2 * D * (x * x) := by sorry
