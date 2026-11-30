-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_cfc_posPart_sorted_signs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:53:21.383781+00:00
-- url     : https://prove2.me/submissions/8bb31a44-3e5a-48f2-9fd3-f4b679b7a81e

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_8f.hex_7d.Thm_OlevskiiGram_supportInequality_from_cfc_posPart_initialSegment
import Theorems.hex_0d.hex_92.Thm_OlevskiiGram_trace_posPart_eq_sum_initialSegment_of_sorted_signs

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N m : ℕ} (hN : m + 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (htracePosParts :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      (A⁺).trace = ∑ i : Fin N, (hT.eigenvalues hn i)⁺)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (hnonpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ i : Fin N, m + 1 ≤ (i : ℕ) → hT.eigenvalues hn i ≤ 0) :
    ∃ x : Fin N → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix (Fin N) (Fin N) ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  have htrace :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      (A⁺).trace = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r) :=
    trace_posPart_eq_sum_initialSegment_of_sorted_signs
      hN A hSym htracePosParts hpos hnonpos
  exact supportInequality_from_cfc_posPart_initialSegment hN A hSym hpos htrace
end OlevskiiGram
