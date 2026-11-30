-- Prove2me | solution 1 for BookProof.ShiftedQuadraticDegenerate.exists_shiftedHMat_diagonal_flow
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:41:07.044106+00:00
-- url     : https://prove2.me/submissions/68a566d5-cd61-441f-af84-4a4b6124cc07

-- Generated from ChapterShiftedQuadraticDegenerate.lean — solution of BookProof.ShiftedQuadraticDegenerate.exists_shiftedHMat_diagonal_flow
import Mathlib
import Definitions.hex_3a.hex_3f.Def_ChapterShiftedQuadraticDegenerate
import Theorems.hex_38.hex_a7.Thm_BookProof_ShiftedHermiteCore_polyGaussCoreT_dense
import Theorems.hex_df.hex_71.Thm_BookProof_ShiftedQuadraticMatrix_hermiteTRLp_mem_coreT
import Theorems.hex_3c.hex_d5.Thm_BookProof_ShiftedQuadraticMatrix_shiftedHMatOp_hermiteTRLp
import Theorems.hex_f0.hex_a2.Thm_BookProof_ShiftedQuadraticMatrix_shiftedHMatOp_rotConj_deficiencyTrivialAt
import Theorems.hex_de.hex_4f.Thm_BookProof_ShiftedQuadraticMatrix_shiftedHMatOp_rotConj_symmetric
import Theorems.hex_93.hex_17.Thm_BookProof_StoneEigenflow_exists_diagonal_stone_flow
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_33.hex_5e.Def_ChapterStoneEigenflow
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.ShiftedQuadraticDegenerate




open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HyperbolicQuadratic
open BookProof.QuadraticRotation
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic
open BookProof.ShiftedQuadraticMatrix
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.StoneEigenflow

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1)
    (c : Fin d → ℝ) (a k : Vd d) (b b' : Fin d → ℝ)
    (hsym : ∀ i j, rotConj O c i j = rotConj O c j i)
    (ha : ∀ i, ∑ j, rotConj O c i j * a j = -2 * b i)
    (hk : ∀ i, ∑ j, rotConj O c i j * k j = -(b' i) / 2) :
    ∃ (T : UnboundedSelfAdjoint (L2d d)) (U : ℝ → (L2d d →L[ℂ] L2d d)),
      IsSelfAdjointExtension (shiftedHMatOp a k (rotConj O c) b b') T.op ∧
      IsStoneFlow T U ∧
      ∀ (α : Fin d →₀ ℕ) (t : ℝ),
        U t (hermiteTRLp O a k α)
          = Complex.exp (-(Complex.I * ((quadSymbol c α + matShiftConst a k b b' : ℝ) : ℂ) * t))
              • hermiteTRLp O a k α :=
  exists_diagonal_stone_flow _ (polyGaussCoreT_dense a k)
      (shiftedHMatOp_rotConj_symmetric hO c a k b b' hsym ha hk)
      ⟨shiftedHMatOp_rotConj_deficiencyTrivialAt hO c a k b b' hsym ha hk (by simp),
        shiftedHMatOp_rotConj_deficiencyTrivialAt hO c a k b b' hsym ha hk (by simp)⟩
      (fun α => (⟨hermiteTRLp O a k α, hermiteTRLp_mem_coreT O a k α⟩ : polyGaussCoreT a k))
      (fun α => quadSymbol c α + matShiftConst a k b b')
      (fun α => shiftedHMatOp_hermiteTRLp hO c a k b b' hsym ha hk α
        (hermiteTRLp_mem_coreT O a k α))
