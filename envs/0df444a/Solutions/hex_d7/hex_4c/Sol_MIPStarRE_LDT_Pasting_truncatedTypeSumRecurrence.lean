-- Prove2me | solution 1 for MIPStarRE.LDT.Pasting.truncatedTypeSumRecurrence
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T02:16:31.990983+00:00
-- url     : https://prove2.me/submissions/8f232c94-c277-4686-af57-cc6acd68036c

/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/Pasting/Bernoulli/TruncatedSums.lean
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/LIDT/MIPStarRE/LDT/Pasting/Bernoulli/TruncatedSums.lean (solution of MIPStarRE.LDT.Pasting.truncatedTypeSumRecurrence);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Invertible.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Opposites
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Nonneg.Basic
import Mathlib.Algebra.Order.Nonneg.Module
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Nonempty
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Logic.Unique
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs
import Definitions.hex_db.hex_56.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_61.hex_cb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_5c.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_98.hex_93.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_a4.hex_ae.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_43.hex_65.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_b9.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_6d.hex_44.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_eb.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_89.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_f1.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_6a.hex_43.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_9e.hex_70.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_6b.hex_aa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_53.hex_87.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_d5.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_af.hex_7a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Defs_Tuples
import Definitions.hex_4c.hex_a2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_TruncatedSums

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPStarRE.LDT.Pasting
open MIPStarRE.LDT
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem _root_.solution
    (G : MIPStarRE.Quantum.Op ι)
    (hGpsd : 0 ≤ G)
    (hGleOne : G ≤ 1)
    (d prefixLen : ℕ)
    {tailLen : ℕ} (τtail : GHatType tailLen) :
    (truncatedTypeSums G d prefixLen τtail)ᴴ = truncatedTypeSums G d prefixLen τtail ∧
      0 ≤ truncatedTypeSums G d prefixLen τtail ∧
      truncatedTypeSums G d prefixLen τtail ≤ 1 ∧
      truncatedTypeSums G d (prefixLen + 1) τtail =
        truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G +
          truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
  /-
  Paper reference: `references/ldt-paper/ld-pasting.tex`,
  `lem:truncated-type-sum-recurrence`.
  The proof is the commuting-polynomial argument in `G` and `I - G`.
  -/
  have hnonneg :
      0 ≤ truncatedTypeSums G d prefixLen τtail := by
    unfold truncatedTypeSums
    refine Finset.sum_nonneg ?_
    intro τprefix _
    split_ifs with hcond
    · exact gHatTypeOperator_nonneg G hGpsd hGleOne τprefix
    · simp
  have hle_one :
      truncatedTypeSums G d prefixLen τtail ≤ 1 := by
    calc
      truncatedTypeSums G d prefixLen τtail
        ≤ ∑ τprefix : GHatType prefixLen, gHatTypeOperator G τprefix := by
            unfold truncatedTypeSums
            refine Finset.sum_le_sum ?_
            intro τprefix _
            split_ifs with hcond
            · exact le_rfl
            · exact gHatTypeOperator_nonneg G hGpsd hGleOne τprefix
      _ = 1 := full_gHatType_sum_eq_one G prefixLen
  have hherm :
      (truncatedTypeSums G d prefixLen τtail)ᴴ = truncatedTypeSums G d prefixLen τtail := by
    exact (Matrix.nonneg_iff_posSemidef.mp hnonneg).isHermitian.eq
  have hsplit :
      truncatedTypeSums G d (prefixLen + 1) τtail =
        ∑ p : Bool × GHatType prefixLen,
          if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons p.1 p.2)
          else (0 : MIPStarRE.Quantum.Op ι) := by
    unfold truncatedTypeSums
    exact (Fintype.sum_equiv
      ((Fin.consEquiv (fun _ : Fin (prefixLen + 1) => Bool)).symm)
      (fun τprefix =>
        if d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight τtail then
          gHatTypeOperator G τprefix
        else (0 : MIPStarRE.Quantum.Op ι))
      (fun p =>
        if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
          gHatTypeOperator G (Fin.cons p.1 p.2)
        else (0 : MIPStarRE.Quantum.Op ι))
      (by
        intro τprefix
        simp))
  have hprod :
      (∑ p : Bool × GHatType prefixLen,
          if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons p.1 p.2)
          else (0 : MIPStarRE.Quantum.Op ι)) =
        ∑ b : Bool,
          ∑ τprefix : GHatType prefixLen,
            if d + 1 ≤ gHatTypeWeight (Fin.cons b τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons b τprefix)
            else (0 : MIPStarRE.Quantum.Op ι) := by
    simpa using
      (Fintype.sum_prod_type' (f := fun b τprefix =>
        if d + 1 ≤ gHatTypeWeight (Fin.cons b τprefix) + gHatTypeWeight τtail then
          gHatTypeOperator G (Fin.cons b τprefix)
        else (0 : MIPStarRE.Quantum.Op ι)))
  have htrue :
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons true τprefix)
          else (0 : MIPStarRE.Quantum.Op ι))) =
        truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G := by
    calc
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons true τprefix)
          else (0 : MIPStarRE.Quantum.Op ι)))
        =
          ∑ τprefix : GHatType prefixLen,
            ((if d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight (prependTypeBit true τtail) then
              gHatTypeOperator G τprefix
            else (0 : MIPStarRE.Quantum.Op ι)) * G) := by
              refine Finset.sum_congr rfl ?_
              intro τprefix _
              have hcond :
                  (d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail) ↔
                    (d + 1 ≤ gHatTypeWeight τprefix +
                      gHatTypeWeight (prependTypeBit true τtail)) := by
                have hprefix :
                    gHatTypeWeight (Fin.cons true τprefix : GHatType (prefixLen + 1)) =
                      gHatTypeWeight τprefix + 1 := by
                  simpa [prependTypeBit] using gHatTypeWeight_prepend_true τprefix
                rw [hprefix, gHatTypeWeight_prepend_true]
                omega
              by_cases h : d + 1 ≤ gHatTypeWeight τprefix +
                  gHatTypeWeight (prependTypeBit true τtail)
              · have h' :
                    d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) +
                      gHatTypeWeight τtail :=
                  hcond.mpr h
                rw [if_pos h', if_pos h]
                simpa [prependTypeBit] using gHatTypeOperator_prepend_true G τprefix
              · have h' :
                    ¬ d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) +
                      gHatTypeWeight τtail := by
                  exact fun h' => h (hcond.mp h')
                simp [h, h']
      _ = truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G := by
            unfold truncatedTypeSums
            rw [Finset.sum_mul]
  have hfalse :
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons false τprefix)
          else (0 : MIPStarRE.Quantum.Op ι))) =
        truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
    calc
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons false τprefix)
          else (0 : MIPStarRE.Quantum.Op ι)))
        =
          ∑ τprefix : GHatType prefixLen,
            ((if d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight (prependTypeBit false τtail) then
              gHatTypeOperator G τprefix
            else (0 : MIPStarRE.Quantum.Op ι)) * (1 - G)) := by
              refine Finset.sum_congr rfl ?_
              intro τprefix _
              have hcond :
                  (d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail) ↔
                    (d + 1 ≤ gHatTypeWeight τprefix +
                      gHatTypeWeight (prependTypeBit false τtail)) := by
                have hprefix :
                    gHatTypeWeight (Fin.cons false τprefix : GHatType (prefixLen + 1)) =
                      gHatTypeWeight τprefix := by
                  simpa [prependTypeBit] using gHatTypeWeight_prepend_false τprefix
                simp [hprefix, gHatTypeWeight_prepend_false]
              by_cases h : d + 1 ≤ gHatTypeWeight τprefix +
                  gHatTypeWeight (prependTypeBit false τtail)
              · have h' :
                    d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) +
                      gHatTypeWeight τtail :=
                  hcond.mpr h
                rw [if_pos h', if_pos h]
                simpa [prependTypeBit] using gHatTypeOperator_prepend_false G τprefix
              · have h' :
                    ¬ d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) +
                      gHatTypeWeight τtail := by
                  exact fun h' => h (hcond.mp h')
                simp [h, h']
      _ = truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
            unfold truncatedTypeSums
            rw [Finset.sum_mul]
  refine ⟨hherm, hnonneg, hle_one, ?_⟩
  calc
    truncatedTypeSums G d (prefixLen + 1) τtail
      = ∑ p : Bool × GHatType prefixLen,
          if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons p.1 p.2)
          else (0 : MIPStarRE.Quantum.Op ι) := hsplit
    _ = ∑ b : Bool,
          ∑ τprefix : GHatType prefixLen,
            if d + 1 ≤ gHatTypeWeight (Fin.cons b τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons b τprefix)
            else (0 : MIPStarRE.Quantum.Op ι) := hprod
    _ = (∑ τprefix : GHatType prefixLen,
            (if d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons true τprefix)
            else (0 : MIPStarRE.Quantum.Op ι))) +
          (∑ τprefix : GHatType prefixLen,
            (if d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons false τprefix)
            else (0 : MIPStarRE.Quantum.Op ι))) := by
              rw [Fintype.sum_bool]
    _ = truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G +
          truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
            rw [htrue, hfalse]
end MIPStarRE.LDT.Pasting
