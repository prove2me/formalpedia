-- Prove2me | solution 1 for BookProof.ChapterSolidHarmonic.hasFDerivAt_radialFactor
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:47:28.118825+00:00
-- url     : https://prove2.me/submissions/bfafe0f6-2c9e-430c-83fb-e5ac4034ad0a

-- Generated from ChapterSolidHarmonic.lean — solution of BookProof.ChapterSolidHarmonic.hasFDerivAt_radialFactor
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Theorems.hex_8c.hex_0e.Thm_BookProof_ChapterSolidHarmonicTools_hasFDerivAt_cylTerm
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
open BookProof.ChapterSolidHarmonic




open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
theorem solution (e : E) (l μ : ℕ) (x : E) :
    HasFDerivAt (radialFactor e l μ)
      (∑ m ∈ Finset.range ((l - μ) / 2 + 1),
        ((derivative^[μ] (legendre l)).coeff (l - μ - 2 * m)) •
          ((((l - μ - 2 * m : ℕ) : ℝ) * (⟪e, x⟫_ℝ) ^ (l - μ - 2 * m - 1) * (‖x‖ ^ 2) ^ m)
              • innerCLM E e
            + (2 * m * (⟪e, x⟫_ℝ) ^ (l - μ - 2 * m) * (‖x‖ ^ 2) ^ (m - 1)) • innerCLM E x)) x := by

  refine HasFDerivAt.fun_sum (u := Finset.range ((l - μ) / 2 + 1)) fun m _ => ?_
  exact (hasFDerivAt_cylTerm e (l - μ - 2 * m) m x).const_mul
    ((derivative^[μ] (legendre l)).coeff (l - μ - 2 * m))
