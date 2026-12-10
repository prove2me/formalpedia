-- Prove2me | Theorems.hex_1e.hex_b6.Thm_SpectralBraess_asymmetric_cheeger_spectral_rift
-- name    : SpectralBraess.asymmetric_cheeger_spectral_rift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:03:09.163634+00:00
-- url     : https://prove2.me/theorems/1eb6b456-8282-5a6f-aa48-34ac6ee87302
-- title:
--   Asymmetric cheeger spectral rift: Theorem 3(a): Strict improvement of geometric-mean bound over minimum-degree bound
-- statement:
--   Theorem 3(a): Strict improvement of geometric-mean bound over minimum-degree bound
--       and of Psi(r, s; 1) = 1 - 1/sqrt((r+1)(s+1)) over geometric-mean bound sqrt(rs)/(sqrt(rs)+1),
--       for all 1 <= r < s:
--       (1) sqrt(r*s) + 1 < sqrt((r+1)*(s+1))  <=>  (r + s)^2 > 4*r*s  <=>  (s - r)^2 > 0!
--       (2) 1 - 1/sqrt((r+1)(s+1)) < (r + s)/(r + s + 2)  <=>  2*sqrt((r+1)(s+1)) < r + s + 2
--                                                         <=>  4*(r+1)*(s+1) < (r + s + 2)^2
--                                                         <=>  (s - r)^2 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralBraess.asymmetric_cheeger_spectral_rift` from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L124-L144

theorem SpectralBraess.asymmetric_cheeger_spectral_rift (r s : Int) (hr : 1 ≤ r) (hrs : r < s) :
    -- (1) (sqrt(rs) + 1)^2 < (r+1)*(s+1) <=> 4*r*s < (r + s)^2
    (4 * (r * s) < (r + s) * (r + s)) ∧
    -- (2) Psi(r, s; 1) < Cheeger floor (r+s)/(r+s+2) <=> 4*(r+1)*(s+1) < (r + s + 2)^2
    (4 * ((r + 1) * (s + 1)) < (r + s + 2) * (r + s + 2)) := by sorry
