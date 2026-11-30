-- Prove2me | solution 1 for BookProof.HarmonicOscillator.hermiteC_oscillator
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:43:37.975144+00:00
-- url     : https://prove2.me/submissions/8dbd929e-8570-45b3-b6df-3d31478d3bd2

-- Generated from ChapterHarmonicOscillatorEsa.lean — solution of BookProof.HarmonicOscillator.hermiteC_oscillator
import Mathlib
import Definitions.hex_a9.hex_d3.Def_ChapterHarmonicOscillatorEsa
import Theorems.hex_49.hex_4e.Thm_BookProof_HarmonicOscillator_hermiteC_eq
import Theorems.hex_2d.hex_5c.Thm_BookProof_HarmonicOscillator_deriv_deriv_hermiteC
import Theorems.hex_37.hex_0f.Thm_BookProof_HermiteCore_hermiteFun_oscillator
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
open BookProof.HarmonicOscillator




open MeasureTheory Polynomial BookProof.HermiteCore BookProof.HermiteStrichartzQG
open BookProof.FarisLavine
open BookProof.HermiteCore

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (x : ℝ) :
    -(deriv (deriv (hermiteC n)) x) + ((x ^ 2 / 4 : ℝ) : ℂ) * hermiteC n x
      = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * hermiteC n x := by

  have hreal := hermiteFun_oscillator n x
  have hcx : hermiteC n x = ((hermiteNorm n : ℝ) : ℂ)⁻¹ * ((hermiteFun n x : ℝ) : ℂ) := by
    rw [hermiteC_eq n]
    simp [polyGaussC, hermiteFun]
  rw [deriv_deriv_hermiteC n x, hcx]
  have : ((-(deriv (deriv (hermiteFun n)) x) + x ^ 2 / 4 * hermiteFun n x : ℝ) : ℂ)
      = (((((n : ℝ) + 1 / 2) * hermiteFun n x : ℝ)) : ℂ) := by
    rw [hreal]
  push_cast at this ⊢
  linear_combination ((hermiteNorm n : ℝ) : ℂ)⁻¹ * this
