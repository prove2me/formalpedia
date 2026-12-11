-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_sign_preservation_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:41:00.354085+00:00
-- url     : https://prove2.me/submissions/7022a985-1887-494a-803e-8457ce8ad324

theorem solution (ta u v w : Int) :
    let z := (1 - u * u) * w - v * (ta * u - 1)
    let D := v * v * ((ta - u) * (ta - u)) - (ta * ta - 1) * (1 - u * u)
    (1 - u * u) * (ta * v + u * w) = v * (ta - u) + u * z ∧
    v * v * ((ta - u) * (ta - u)) - u * u * D =
      (1 - u * u) * (v * v * ((ta - u) * (ta - u)) + u * u * (ta * ta - 1)) := by
  grind
