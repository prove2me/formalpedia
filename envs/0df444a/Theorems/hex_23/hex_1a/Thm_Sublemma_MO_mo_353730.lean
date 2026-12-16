-- Prove2me | Theorems.hex_23.hex_1a.Thm_Sublemma_MO_mo_353730
-- name    : Sublemma.MO.mo_353730
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:38.185437+00:00
-- url     : https://prove2.me/theorems/231a7336-434f-5d0e-b9e0-f1e33798e6c0
-- title:
--   A diagonal Gaussian matrix with a fixed eigenbasis
-- statement:
--   For the product of centered Gaussian laws of variances one and four, verify the marginals and show that $X=\operatorname{diag}(x,y)$ has $X^*X$ diagonalized by the identity with eigenvalues $x^2,y^2$. Show that the identity and coordinate swap are unitary and that the fixed eigenbasis and its swapped version have different probabilities of equaling the identity.
-- source:
--   https://mathoverflow.net/questions/353730

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Definitions.hex_01.hex_e0.Def_Sublemma_Defs_mo_353730

set_option autoImplicit false

open Sublemma.Defs.mo_353730
open MeasureTheory ProbabilityTheory
open Problem

namespace Sublemma.MO
theorem mo_353730 :
    let μ : Measure (ℝ × ℝ) :=
      (gaussianReal 0 1).prod (gaussianReal 0 4)
    IsProbabilityMeasure μ ∧
    μ.map Prod.fst = gaussianReal 0 1 ∧
    μ.map Prod.snd = gaussianReal 0 4 ∧
    (∀ ω : ℝ × ℝ, (X ω).conjTranspose * X ω =
      (1 : Mat) * Eigenvalues ω * (1 : Mat).conjTranspose) ∧
    (1 : Mat).conjTranspose * (1 : Mat) = 1 ∧
    Swap.conjTranspose * Swap = 1 ∧
    μ {ω : ℝ × ℝ | (1 : Mat) = 1} ≠
      μ {ω : ℝ × ℝ | Swap * (1 : Mat) = 1} := by sorry
end Sublemma.MO
