-- Prove2me | Theorems.hex_2b.hex_16.Thm_MagneticBrouwerK43_thm3_middle_tail_and_perturbation
-- name    : MagneticBrouwerK43.thm3_middle_tail_and_perturbation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:18:50.032504+00:00
-- url     : https://prove2.me/theorems/2b16db8e-e8b7-5b39-b485-b64ca89c6ca1
-- title:
--   Thm3 middle tail and perturbation: Theorem 3 (Middle-Set `216`, Secondary-Absorption `27/512`, Tail-Set `8`,
-- statement:
--   Theorem 3 (Middle-Set `216`, Secondary-Absorption `27/512`, Tail-Set `8`,
--     and Cubic Perturbation Bounds for Theorem 1.1).
--     (a) `u^4 - 8*u^3 + 432 = (u - 6)^2 * ((u + 2)^2 + 8) >= 0`.
--     (b) `256*v^4 - 256*v^3 + 27 = (4*v - 3)^2 * ((4*v + 1)^2 + 2) >= 0`.
--     (c) `w^2 - 8*w + 16 = (w - 4)^2 >= 0`.
--     (d) For `0 <= p` and `2*p <= q`: `27*q^4 <= (3*q + 2*p)^3 * (q - p)`,
--         mechanizing `(1 - delta)^(-1/3) <= 1 + (2/3)*delta` for `0 <= delta <= 1/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticBrouwerK43.thm3_middle_tail_and_perturbation` from `src/lean/MagneticBrouwerK43Core.lean` (`ARR-2026-7QWGVECCR7953SDG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Breakdown of Brouwer's Laplacian Conjecture over Signed, Complex Magnetic, and Quaternionic Graphs: The Exact (3/2^(7/3)) k^(4/3) Asymptotic Law and Fixed", AIRR.SCIENCE record ARR-2026-7QWGVECCR7953SDG, https://airr.science/papers/ARR-2026-7QWGVECCR7953SDG/ (DOI: 10.5281/zenodo.24731535) â€” src/lean/MagneticBrouwerK43Core.lean#L95-L241

theorem MagneticBrouwerK43.thm3_middle_tail_and_perturbation (u v w p q : Int)
    (hp : 0 ≤ p) (hpq : 2 * p ≤ q) :
    (0 ≤ u * u * u * u - 8 * (u * u * u) + 432) ∧
    (0 ≤ 256 * (v * v * v * v) - 256 * (v * v * v) + 27) ∧
    (0 ≤ w * w - 8 * w + 16) ∧
    (27 * (q * q * q * q) ≤ (3 * q + 2 * p) * (3 * q + 2 * p) * (3 * q + 2 * p) * (q - p)) := by sorry
