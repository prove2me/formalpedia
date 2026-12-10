-- Prove2me | Theorems.hex_3f.hex_e3.Thm_SpectralBraess_localization_root_bracketing
-- name    : SpectralBraess.localization_root_bracketing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:03:44.25199+00:00
-- url     : https://prove2.me/theorems/3fe3ab9a-ab1f-5021-90ce-2e35bfc611df
-- title:
--   Localization root bracketing: Theorem 4(a) Root Existence Check: For 0 < lam < 1 (represented as lam = a/b with 0 < a < b)
-- statement:
--   Theorem 4(a) Root Existence Check: For 0 < lam < 1 (represented as lam = a/b with 0 < a < b)
--       and r >= 2, the localization polynomial P(t) = (1 - r*lam/2)*t^2 - 2*t + (1 - lam)
--       satisfies P(0) = 1 - lam > 0 and P(1) = -lam*(r + 2)/2 < 0, certifying a unique root t_* in (0, 1).
--       In cleared integer form (multiplying by 2*b):
--       P_int(0) = 2*(b - a) > 0, and P_int(1) = -a*(r + 2) < 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralBraess.localization_root_bracketing` from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L262-L274

theorem SpectralBraess.localization_root_bracketing (r a b : Int) (hr : 2 ≤ r) (ha : 0 < a) (hab : a < b) :
    (0 < 2 * (b - a)) ∧
    ((2 * b - r * a) * 1 - 4 * b + 2 * (b - a) = -(a * (r + 2))) ∧
    (-(a * (r + 2)) < 0) := by sorry
