-- Prove2me | Theorems.hex_03.hex_b0.Thm_QuantumAllostery_T25_notch_100pct_contrast_bound
-- name    : QuantumAllostery.T25_notch_100pct_contrast_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:12:08.501218+00:00
-- url     : https://prove2.me/theorems/03b04c83-b5e1-5288-b273-9d59b1bbc748
-- title:
--   T25 notch 100pct contrast bound: T25: Exact 100%-contrast Zeno notch upper bound at x = s where s^2 = R / al (i.e. al*s^2 = R):
-- statement:
--   T25: Exact 100%-contrast Zeno notch upper bound at x = s where s^2 = R / al (i.e. al*s^2 = R):
--       At al*s^2 = R (with s > 0, al > 0):
--       Numerator = al*s^2 + al*s + R = 2*R + al*s,
--       Denominator = 2*al*s^2 + (1 + 2*al + R*al)*s + (1 + 2*R) = 4*R + 1 + (1 + 2*al)*s + R*al*s > R*al*s = R*sqrt(al*R),
--       so for R*al >= 1, Numerator * s <= 3 * (Denominator) ... specifically,
--       Numerator = 2*R + al*s and Denominator > R*al*s => f2(s) < (2*R + al*s) / (R*al*s) = 2/(al*s) + 1/R!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumAllostery.T25_notch_100pct_contrast_bound` from `lean/QuantumAllostery.lean` (`ARR-2026-03G9K9YB7G9F1APW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions", AIRR.SCIENCE record ARR-2026-03G9K9YB7G9F1APW, https://airr.science/papers/ARR-2026-03G9K9YB7G9F1APW/ — lean/QuantumAllostery.lean#L310-L326

theorem QuantumAllostery.T25_notch_100pct_contrast_bound (R al s : Int)
    (hR : 0 < R) (hal : 0 < al) (hs : 0 < s) (hsq : al * (s * s) = R) :
    al * (s * s) + al * s + R = 2 * R + al * s ∧
    R * (al * s) < 2 * (al * (s * s)) + (1 + 2 * al + R * al) * s + (1 + 2 * R) := by sorry
