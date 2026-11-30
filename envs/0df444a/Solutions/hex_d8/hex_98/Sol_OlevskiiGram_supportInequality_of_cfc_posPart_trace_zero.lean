-- Prove2me | solution 1 for OlevskiiGram.supportInequality_of_cfc_posPart_trace_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:43:22.341427+00:00
-- url     : https://prove2.me/submissions/bcc29937-2468-4ec7-ae4e-75f8baf20ac6

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_78.hex_de.Thm_OlevskiiGram_supportUpperBound_cfc_posPart

attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (htrace0 : (A⁺).trace = 0) :
    ∃ x : Fin N → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix (Fin N) (Fin N) ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  refine ⟨0, ?_, ?_⟩
  · intro i
    simp
  · intro G hGsym hGbetween
    have hupper := supportUpperBound_cfc_posPart A hSym G hGsym hGbetween
    rw [htrace0] at hupper
    simpa [realQuadraticForm] using hupper
end OlevskiiGram
