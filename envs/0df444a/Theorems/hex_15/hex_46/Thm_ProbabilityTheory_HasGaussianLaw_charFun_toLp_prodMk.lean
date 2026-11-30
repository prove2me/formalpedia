-- Prove2me | Theorems.hex_15.hex_46.Thm_ProbabilityTheory_HasGaussianLaw_charFun_toLp_prodMk
-- name    : ProbabilityTheory.HasGaussianLaw.charFun_toLp_prodMk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:15:09.023366+00:00
-- url     : https://prove2.me/theorems/15460c7b-1d88-5068-9621-6e228dbb14dc
-- title:
--   Probability Theory Has Gaussian Law: char Fun to Lp prod Mk
-- statement:
--   The source theorem `ProbabilityTheory.HasGaussianLaw.charFun_toLp_prodMk` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/HasGaussianLaw.lean#L38-L62

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction



open MeasureTheory ProbabilityTheory Finset WithLp Complex
open scoped NNReal

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}



variable [Fintype ι]

theorem ProbabilityTheory.HasGaussianLaw.charFun_toLp_prodMk {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (ξ : WithLp 2 (ℝ × ℝ)) :
    charFun (P.map (fun ω ↦ toLp 2 (X ω, Y ω))) ξ =
      exp ((ξ.fst * P[X] + ξ.snd * P[Y]) * I -
        (ξ.fst ^ 2 * Var[X; P] +
          2 * ξ.fst * ξ.snd * cov[X, Y; P] + ξ.snd ^ 2 * Var[Y; P]) / 2) := by sorry
