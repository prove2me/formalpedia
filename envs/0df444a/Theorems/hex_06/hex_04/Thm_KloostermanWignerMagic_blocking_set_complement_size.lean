-- Prove2me | Theorems.hex_06.hex_04.Thm_KloostermanWignerMagic_blocking_set_complement_size
-- name    : KloostermanWignerMagic.blocking_set_complement_size
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:41:27.93143+00:00
-- url     : https://prove2.me/theorems/060494fc-72f1-5ec7-88a7-284bfe017d75
-- title:
--   Blocking set complement size: Jamison-Brouwer-Schrijver negative-support ceiling: p^2 - (2*p - 1) = (p - 1)^2
-- statement:
--   Jamison-Brouwer-Schrijver negative-support ceiling: p^2 - (2*p - 1) = (p - 1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.blocking_set_complement_size` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L164-L167

theorem KloostermanWignerMagic.blocking_set_complement_size (p : Int) :
    p * p - (2 * p - 1) = (p - 1) * (p - 1) := by sorry
