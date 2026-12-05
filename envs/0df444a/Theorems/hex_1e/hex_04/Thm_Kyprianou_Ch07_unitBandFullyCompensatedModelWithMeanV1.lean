-- Prove2me | Theorems.hex_1e.hex_04.Thm_Kyprianou_Ch07_unitBandFullyCompensatedModelWithMeanV1
-- name    : Kyprianou.Ch07.unitBandFullyCompensatedModelWithMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T18:09:41.795808+00:00
-- url     : https://prove2.me/theorems/1e049742-b6ad-5d51-b897-4c06113fbb75
-- title:
--   Unit-band pure-jump model with prescribed mean
-- statement:
--   For a Lévy measure supported on the closed unit band and any prescribed real mean, there exists a pure-jump Lévy model with that mean at time one and the fully compensated Lévy characteristic exponent with the corresponding linear term.

import Mathlib
import Theorems.hex_8f.hex_c8.Thm_Kyprianou_Ch07_pureJumpModelWithIntegrableLargeJumpMeanV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.unitBandFullyCompensatedModelWithMeanV1 (Pi : Measure ℝ) (mu : ℝ)
    (hPi : ProbabilityTheory.IsLevyMeasure Pi)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (X : NNReal → Ω → ℝ) (b : ℝ),
          IsRealLevyProcess P X ∧ IsLevyKhintchineTriplet P X b 0 Pi ∧
          Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧
          ∀ θ : ℝ,
            Integrable (fun x : ℝ => Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
              Complex.I * (↑(θ*x):ℂ)) Pi ∧
            ∀ t : NNReal, (∫ w, Complex.exp (Complex.I * (↑(θ*X t w):ℂ)) ∂P) =
              Complex.exp ((t:ℝ) * (Complex.I*(↑(θ*mu):ℂ) +
                ∫ x, Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 - Complex.I * (↑(θ*x):ℂ) ∂Pi)) := by sorry
