-- Prove2me | Theorems.hex_32.hex_84.Thm_KloostermanWignerMagic_parseval_sum_pos
-- name    : KloostermanWignerMagic.parseval_sum_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:40:21.274165+00:00
-- url     : https://prove2.me/theorems/32840177-1d18-553b-a424-f0b1c2dbc097
-- title:
--   Parseval sum pos: Exact positive value of the Kloosterman 2nd moment for all p >= 3
-- statement:
--   Exact positive value of the Kloosterman 2nd moment for all p >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.parseval_sum_pos` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L49-L55

theorem KloostermanWignerMagic.parseval_sum_pos (p : Int) (hp : 3 ≤ p) :
    0 < p * p - 2 * p - 1 := by sorry
