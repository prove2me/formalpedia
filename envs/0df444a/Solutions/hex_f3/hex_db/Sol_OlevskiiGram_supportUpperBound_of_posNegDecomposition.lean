-- Prove2me | solution 1 for OlevskiiGram.supportUpperBound_of_posNegDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:50.889454+00:00
-- url     : https://prove2.me/submissions/74cb732d-6616-4243-88f0-5b9843c406e1

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_50.hex_db.Thm_OlevskiiGram_positiveSemidefinite_trace_mul_nonneg
import Theorems.hex_bd.hex_fe.Thm_OlevskiiGram_hasPositivePartSupportFunction_of_realPSD

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Apos Aneg : Matrix n n ℝ)
    (hAeq : A = Apos - Aneg)
    (hAposSym : RealSymmetric Apos) (hAnegSym : RealSymmetric Aneg)
    (hAposPSD : RealPSD Apos) (hAnegPSD : RealPSD Aneg) :
    ∀ G : Matrix n n ℝ,
      RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
        (A * G).trace ≤ Apos.trace := by
  intro G hGsym hGbetween
  have hposUpper : (Apos * G).trace ≤ Apos.trace :=
    (hasPositivePartSupportFunction_of_realPSD Apos hAposSym hAposPSD).1
      G hGsym hGbetween
  have hnegNonneg : 0 ≤ (Aneg * G).trace :=
    positiveSemidefinite_trace_mul_nonneg Aneg G
      hAnegSym hGsym hAnegPSD hGbetween.1
  have hsplit : (A * G).trace = (Apos * G).trace - (Aneg * G).trace := by
    rw [hAeq]
    simp [Matrix.sub_mul]
  rw [hsplit]
  linarith
end OlevskiiGram
