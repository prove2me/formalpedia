-- Prove2me | solution 1 for JensenOperatorInequality.jensenColumn_of_opConvexOnAll_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:33.284056+00:00
-- url     : https://prove2.me/submissions/8fd0e4a6-d5e6-4ff0-befb-e47b099595c0

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Theorems.hex_4e.hex_b8.Thm_JensenOperatorInequality_finite_compression_spectrum_subset
import Theorems.hex_34.hex_39.Thm_JensenOperatorInequality_IntervalCompression_contraction
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_b2.hex_37.Thm_HansenPedersen_ConvexityCharacterization_unitaryConjStarAlgHom_apply
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_e5.hex_01.Thm_JensenOperatorInequality_blockDiagonal_eq_blockOp
import Theorems.hex_22.hex_d0.Thm_JensenOperatorInequality_blockDiagonal_le_blockDiagonal
import Theorems.hex_e1.hex_a5.Thm_JensenOperatorInequality_blockDiagonal_le_left
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_29.hex_c2.Thm_JensenOperatorInequality_blockDiagonal_selfAdjoint
import Theorems.hex_54.hex_d0.Thm_JensenOperatorInequality_blockOp_mul
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_04.hex_47.Thm_JensenOperatorInequality_cfcR_blockDiagonal
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
namespace IntervalCompression
open HansenPedersen hiding cfcR
open HansenPedersen.ConvexityCharacterization
open scoped HansenPedersen.ConvexityCharacterization.ContractionInstances
end IntervalCompression
omit [Nontrivial ℋ] in
private lemma interval_block_compression (A B X Y : ℋ →L[ℂ] ℋ) :
    star (blockOp X 0 Y 0) * blockDiagonal A B * blockOp X 0 Y 0 =
      blockDiagonal (star X * A * X + star Y * B * Y) 0 := by
  rw [blockOp_star, blockDiagonal_eq_blockOp, blockOp_mul, blockOp_mul,
    blockDiagonal_eq_blockOp]
  congr 1 <;> simp [mul_assoc]
omit [Nontrivial ℋ] in
private lemma interval_block_gram (X Y : ℋ →L[ℂ] ℋ) :
    star (blockOp X 0 Y 0) * blockOp X 0 Y 0 =
      blockDiagonal (star X * X + star Y * Y) 0 := by
  have hone : blockDiagonal (1 : ℋ →L[ℂ] ℋ) 1 = 1 :=
    map_one (blockDiagonalHom (ℋ := ℋ))
  simpa [hone] using interval_block_compression (1 : ℋ →L[ℂ] ℋ) 1 X Y
omit [Nontrivial ℋ] in
private lemma interval_zero_spectrum {I : Set ℝ} (h0 : 0 ∈ I) :
    spectrum ℝ (0 : ℋ →L[ℂ] ℋ) ⊆ I := by
  simpa using (CFC.spectrum_algebraMap_subset (A := ℋ →L[ℂ] ℋ) (0 : ℝ)).trans
    (Set.singleton_subset_iff.mpr h0)
omit [Nontrivial ℋ] in
private lemma interval_block_spectrum {I : Set ℝ} {A B : ℋ →L[ℂ] ℋ}
    (hA : spectrum ℝ A ⊆ I) (hB : spectrum ℝ B ⊆ I) :
    spectrum ℝ (blockDiagonal A B) ⊆ I := by
  exact (AlgHom.spectrum_apply_subset (blockDiagonalHom (ℋ := ℋ)) (A, B)).trans
    (by simpa only [Prod.spectrum_eq] using Set.union_subset hA hB)
end JensenOperatorInequality
end

set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_501
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_502
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_503
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_504
namespace JensenOperatorInequality
theorem _root_.solution {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hf : OperatorConvexOnAll.{u} I f)
    (hc : ContinuousOn f I) (hf0 : f 0 ≤ 0)
    (A B X Y : ℋ →L[ℂ] ℋ) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAs : spectrum ℝ A ⊆ I) (hBs : spectrum ℝ B ⊆ I)
    (hXY : star X * X + star Y * Y ≤ 1) :
    cfcR f (star X * A * X + star Y * B * Y) ≤
      star X * cfcR f A * X + star Y * cfcR f B * Y := by
  have hsum := finite_compression_spectrum_subset (ι := Fin 2) hI h0
    ![A, B] ![X, Y] (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption) (by simpa [Fin.sum_univ_two] using hXY)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have hgram : star (blockOp X 0 Y 0) * blockOp X 0 Y 0 ≤ 1 := by
    rw [interval_block_gram]
    have hone : blockDiagonal (1 : ℋ →L[ℂ] ℋ) 1 = 1 :=
      map_one (blockDiagonalHom (ℋ := ℋ))
    rw [← hone]
    exact blockDiagonal_le_blockDiagonal hXY zero_le_one
  have hnorm : ‖blockOp X 0 Y 0‖ ≤ 1 := by
    have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (star_mul_self_nonneg (blockOp X 0 Y 0))).mpr hgram
    rw [CStarRing.norm_star_mul_self] at hn
    nlinarith [norm_nonneg (blockOp X 0 Y 0)]
  have hh := IntervalCompression.contraction hI h0 hc (@hf) hf0
    (blockDiagonal_selfAdjoint hA hB) (interval_block_spectrum hAs hBs) hnorm
  rw [interval_block_compression,
    cfcR_blockDiagonal f _ _ hsum.1 (by simp)
      (hc.mono (Set.union_subset hsum.2 (interval_zero_spectrum h0))),
    cfcR_blockDiagonal f A B hA hB (hc.mono (Set.union_subset hAs hBs)),
    interval_block_compression] at hh
  exact blockDiagonal_le_left hh
end JensenOperatorInequality
