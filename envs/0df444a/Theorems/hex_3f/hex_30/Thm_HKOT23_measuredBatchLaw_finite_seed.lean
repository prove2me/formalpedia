-- Prove2me | Theorems.hex_3f.hex_30.Thm_HKOT23_measuredBatchLaw_finite_seed
-- name    : HKOT23.measuredBatchLaw_finite_seed
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-04T17:40:22.337497+00:00
-- url     : https://prove2.me/theorems/3f30da5a-4eb7-5dd5-bba0-251ff5d8a122
-- title:
--   Exact measured batch law for independent finite basis seeds
-- statement:
--   When the basis distribution is a finite sum of equal-weight Dirac measures indexed by seed words, the HKOT measured batch law is the corresponding finite weighted sum of Dirac measures on transcripts. The weight of a transcript is the product of the seed weights and the corresponding single-copy Born probabilities. Different seeds may select the same physical unitary.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C, exact finite-seed implementation of the measured basis/outcome law.

import Mathlib
import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability

set_option autoImplicit false
open MeasureTheory HKOT23
open scoped ENNReal

theorem HKOT23.measuredBatchLaw_finite_seed
    {d m : ℕ} {S : Type} [Fintype S]
    (V : S → Matrix.unitaryGroup (Fin d) ℂ) (c : ℝ≥0∞)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (hμ : μ = c • ∑ r : S, Measure.dirac (V r))
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (hborn : Measurable (fun z => ENNReal.ofReal (singleBornWeight u z))) :
    measuredBatchLaw m μ u =
      ∑ a : Fin m → S × Fin d,
        (∏ i : Fin m, c * ENNReal.ofReal (singleBornWeight u (V (a i).1, (a i).2))) •
          Measure.dirac (fun i : Fin m => (V (a i).1, (a i).2)) := by sorry
