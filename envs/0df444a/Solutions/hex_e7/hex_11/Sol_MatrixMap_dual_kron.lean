-- Prove2me | solution 1 for MatrixMap.dual_kron
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:55:22.336749+00:00
-- url     : https://prove2.me/submissions/0d8930f2-a571-45df-afdb-4b8b4aad69dd

import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.hex_91.hex_f1.Def_QuantumInfo_Channels_Bundled
import Definitions.hex_95.hex_1a.Def_QuantumInfo_Channels_Dual
import Definitions.hex_79.hex_05.Def_QuantumInfo_Channels_MatrixMap
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Definitions.hex_4c.hex_d4.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
import Definitions.hex_bc.hex_78.Def_QuantumInfo_ForMathlib_HermitianMat_CFC
import Definitions.hex_49.hex_1e.Def_QuantumInfo_ForMathlib_HermitianMat_Inner
import Definitions.hex_d3.hex_b5.Def_QuantumInfo_ForMathlib_HermitianMat_LogExp
import Definitions.hex_b8.hex_26.Def_QuantumInfo_ForMathlib_HermitianMat_NonSingular
import Definitions.hex_4a.hex_b4.Def_QuantumInfo_ForMathlib_HermitianMat_Order
import Definitions.hex_5f.hex_17.Def_QuantumInfo_ForMathlib_HermitianMat_Proj
import Definitions.hex_e0.hex_8e.Def_QuantumInfo_ForMathlib_HermitianMat_Reindex
import Definitions.hex_ff.hex_5a.Def_QuantumInfo_ForMathlib_HermitianMat_Trace
import Definitions.hex_17.hex_24.Def_QuantumInfo_ForMathlib_IsMaximalSelfAdjoint
import Definitions.hex_84.hex_02.Def_QuantumInfo_ForMathlib_Matrix
import Definitions.hex_94.hex_56.Def_QuantumInfo_ForMathlib_Misc
import Definitions.hex_57.hex_4f.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
import Definitions.hex_d0.hex_2f.Def_QuantumInfo_States_Mixed_MState
import Definitions.hex_da.hex_58.Def_QuantumInfo_States_Pure_Braket
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.TietzeExtension
import Theorems.hex_71.hex_4e.Thm_MatrixMap_Dual_trace_eq
import Theorems.hex_31.hex_71.Thm_MatrixMap_dual_unique

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Dennj Osele
-/

section

/-! # Duals of matrix map

Definitions and theorems about the dual of a matrix map. -/

@[expose] public section

noncomputable section

open ComplexOrder

open scoped Kronecker

variable {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]

variable {R : Type*} [CommRing R]

variable {𝕜 : Type*} [RCLike 𝕜]

namespace MatrixMap

variable [DecidableEq dIn] [DecidableEq dOut] {M : MatrixMap dIn dOut 𝕜}

open MatrixOrder

private lemma matrix_mem_span_kronecker {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] (X : Matrix (A × C) (A × C) 𝕜) :
    X ∈ Submodule.span 𝕜
      (Set.range (fun p : (Matrix A A 𝕜 × Matrix C C 𝕜) => p.1 ⊗ₖ p.2)) := by
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun ⟨a₁, c₁⟩ _ =>
    Submodule.sum_mem _ fun ⟨a₂, c₂⟩ _ => ?_
  rw [show Matrix.single (a₁, c₁) (a₂, c₂) (X (a₁, c₁) (a₂, c₂)) =
      X (a₁, c₁) (a₂, c₂) •
        ((Matrix.single a₁ a₂ 1 : Matrix A A 𝕜) ⊗ₖ
          (Matrix.single c₁ c₂ 1 : Matrix C C 𝕜)) by
    ext ⟨a, c⟩ ⟨a', c'⟩
    by_cases ha₁ : a₁ = a <;> by_cases hc₁ : c₁ = c <;>
      by_cases ha₂ : a₂ = a' <;> by_cases hc₂ : c₂ = c' <;>
      simp [Matrix.single, Matrix.kroneckerMap_apply, ha₁, hc₁, ha₂, hc₂]]
  exact Submodule.smul_mem _ (X (a₁, c₁) (a₂, c₂)) <|
    Submodule.subset_span ⟨
      ((Matrix.single a₁ a₂ 1 : Matrix A A 𝕜),
        (Matrix.single c₁ c₂ 1 : Matrix C C 𝕜)), rfl⟩

end MatrixMap
end
end
end


/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Dennj Osele
-/

/-! # Duals of matrix map

Definitions and theorems about the dual of a matrix map. -/

open ComplexOrder

open scoped Kronecker

variable {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]

variable {R : Type*} [CommRing R]

variable {𝕜 : Type*} [RCLike 𝕜]

open MatrixMap

variable [DecidableEq dIn] [DecidableEq dOut] {M : MatrixMap dIn dOut 𝕜}

open MatrixOrder

theorem solution {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M : MatrixMap A B 𝕜) (N : MatrixMap C D 𝕜) :
    (M ⊗ₖₘ N).dual = M.dual ⊗ₖₘ N.dual := by
  refine dual_unique _ _ ?_
  intro X Y
  induction matrix_mem_span_kronecker X using Submodule.span_induction with
  | mem X hX =>
      rcases hX with ⟨⟨x₁, x₂⟩, rfl⟩
      induction matrix_mem_span_kronecker Y using Submodule.span_induction with
      | mem Y hY =>
          rcases hY with ⟨⟨y₁, y₂⟩, rfl⟩
          simp [MatrixMap.kron_map_of_kron_state, ← Matrix.mul_kronecker_mul,
            Matrix.trace_kronecker, Dual.trace_eq M x₁ y₁, Dual.trace_eq N x₂ y₂]
      | zero => simp
      | add Y₁ Y₂ _ _ hY₁ hY₂ =>
          simpa [map_add, Matrix.mul_add] using congrArg₂ (· + ·) hY₁ hY₂
      | smul a Y _ hY => simpa [map_smul, Matrix.mul_smul] using congrArg (a • ·) hY
  | zero => simp
  | add X₁ X₂ _ _ hX₁ hX₂ =>
      simpa [map_add, Matrix.add_mul] using congrArg₂ (· + ·) hX₁ hX₂
  | smul a X _ hX => simpa [map_smul, smul_mul_assoc] using congrArg (a • ·) hX
