-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_cfc_posPart_sorted_signs_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:48:38.297049+00:00
-- url     : https://prove2.me/submissions/8e7078fc-1592-428c-a2f1-8da1cea4f3ae

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_59.hex_7f.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment_card
import Theorems.hex_cd.hex_3e.Thm_OlevskiiGram_supportInequality_from_upperBound_and_eigenCoordinateData
import Theorems.hex_47.hex_f9.Thm_OlevskiiGram_trace_posPart_eq_sum_initialSegment_of_sorted_signs_card
import Theorems.hex_78.hex_de.Thm_OlevskiiGram_supportUpperBound_cfc_posPart


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (hN : m + 1 ≤ Fintype.card d)
    (A : Matrix d d ℝ) (hSym : RealSymmetric A)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (hnonpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      ∀ i : Fin (Fintype.card d), m + 1 ≤ (i : ℕ) →
        hT.eigenvalues hn i ≤ 0) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  have htrace :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      (A⁺).trace = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r) :=
    trace_posPart_eq_sum_initialSegment_of_sorted_signs_card
      hN A hSym hpos hnonpos
  exact supportInequality_from_upperBound_and_eigenCoordinateData A (A⁺).trace
    (supportUpperBound_cfc_posPart A hSym)
    (hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment_card
      hN A hSym (A⁺).trace hpos htrace)
end OlevskiiGram
