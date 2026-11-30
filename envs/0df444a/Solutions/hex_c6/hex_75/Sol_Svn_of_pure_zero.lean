-- Prove2me | solution 1 for Svn_of_pure_zero
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:58:14.745665+00:00
-- url     : https://prove2.me/submissions/ec43c7fa-36a2-45c8-98bc-853e8a81d3fc

import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.hex_91.hex_f1.Def_QuantumInfo_Channels_Bundled
import Definitions.hex_84.hex_18.Def_QuantumInfo_Channels_CPTP
import Definitions.hex_79.hex_05.Def_QuantumInfo_Channels_MatrixMap
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_67.hex_2a.Def_QuantumInfo_ClassicalInfo_Entropy
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Definitions.hex_2b.hex_aa.Def_QuantumInfo_Entropy_VonNeumann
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
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Multiset.Functor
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
import Theorems.hex_bd.hex_ab.Thm_MState_spectrum_pure_eq_constant

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

section

/-! # Distributions on finite sets

We define the type `Distribution α` on a `Fintype α`. By restricting ourselves to distributoins on
finite types, a lot of notation and casts are greatly simplified.
This suffices for (most) finite-dimensional quantum theory.

-/

@[expose] public section

noncomputable section

open NNReal

open Classical

open BigOperators

namespace ProbDistribution

variable {α β : Type*} [Fintype α] [Fintype β]

@[simp]
private lemma constant_eq {y : α} (x : α) : constant x y = if x = y then 1 else 0 := by
  rfl

end ProbDistribution
end
end
end

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

section

/-! # Shannon entropy

Definitions and facts about the Shannon entropy function -x*ln(x), both on a single
variable and on a distribution.

There is significant overlap with `Real.negMulLog` and `Real.binEntropy` in Mathlib,
and probably these files could be combined in some form. -/

@[expose] public section

noncomputable section

open NNReal

variable {α β : Type*} [Fintype α] [Fintype β]

/-- H₁ of 0 is zero.-/
@[simp]
private lemma H₁_zero_eq_zero : H₁ 0 = 0 := by
  simp [H₁]

/-- H₁ of 1 is zero.-/
@[simp]
private lemma H₁_one_eq_zero : H₁ 1 = 0 := by
  simp [H₁]

/-- The shannon entropy of a constant variable is zero. -/
@[simp]
private theorem Hₛ_constant_eq_zero {i : α} : Hₛ (ProbDistribution.constant i) = 0 := by
  simp [Hₛ, apply_ite]
end
end
end


/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-!
Quantum notions of information and entropy.

We start with quantities of _entropy_, namely the von Neumann entropy and its derived quantities:
 * Quantum conditional entropy, `qConditionalEnt`
 * Quantum mutual information, `qMutualInfo`
 * Coherent information, `coherentInfo`
 * Quantum conditional mutual information, `qcmi`.
and then prove facts about them.
-/

variable {d d₁ d₂ d₃ : Type*}

variable [Fintype d] [Fintype d₁] [Fintype d₂] [Fintype d₃]

variable [DecidableEq d] [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]

variable {dA dB dC dA₁ dA₂ : Type*}

variable [Fintype dA] [Fintype dB] [Fintype dC] [Fintype dA₁] [Fintype dA₂]

variable [DecidableEq dA] [DecidableEq dB] [DecidableEq dC] [DecidableEq dA₁] [DecidableEq dA₂]

variable {𝕜 : Type*} [RCLike 𝕜]

variable {α : ℝ}

open scoped InnerProductSpace RealInnerProductSpace

theorem solution (ψ : Ket d) : Sᵥₙ (MState.pure ψ) = 0 := by
  obtain ⟨i, hi⟩ := MState.spectrum_pure_eq_constant ψ
  rw [Sᵥₙ, hi, Hₛ_constant_eq_zero]
