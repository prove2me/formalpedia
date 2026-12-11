-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_dP_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:40:43.66057+00:00
-- url     : https://prove2.me/submissions/7310866d-9548-4673-a0ca-ef80f24c4141

theorem solution (ta u v w : Int) :
    let q := -(1 - u * u) * (w * w) + 2 * v * (ta * u - 1) * w - (ta * ta - 1) * (1 - v * v)
    let D := v * v * ((ta - u) * (ta - u)) - (ta * ta - 1) * (1 - u * u)
    (1 - u * u) * q + ((1 - u * u) * w - v * (ta * u - 1)) * ((1 - u * u) * w - v * (ta * u - 1)) = D := by
  grind
