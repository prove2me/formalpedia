-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Params.small_mod_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:22:41.031041+00:00
-- url     : https://prove2.me/submissions/52fbbab5-438f-4e23-b545-d7ef0d316563

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Theorems.hex_fe.hex_2e.Thm_OAI_NumberTheory_ABC_Effective_Params_H_pos_q842
import Theorems.hex_52.hex_44.Thm_OAI_NumberTheory_ABC_Effective_Params_X_pos_q842
import Theorems.hex_63.hex_a1.Thm_OAI_NumberTheory_ABC_Effective_Params_k_le_X_q842
import Theorems.hex_29.hex_3f.Thm_OAI_NumberTheory_ABC_Effective_Params_prime_hi_q842
import Theorems.hex_b1.hex_b7.Thm_OAI_NumberTheory_ABC_Effective_Params_prime_q842
import Theorems.hex_26.hex_f7.Thm_OAI_NumberTheory_ABC_Effective_Params_s_le_k_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A few convenient parameter bounds
-/

section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

lemma log_H : log P.H ≤ P.X := by
  rw [P.H_eq, log_pow]
  norm_num
  have hX : 10^10 ≤ P.X := (P.s_lo.trans P.s_le_k_q842).trans P.k_le_X_q842
  have h : log (P.X / 10000) ≤ P.X / 10000 := log_le_self (by positivity)
  rw [log_div P.X_pos_q842.ne' (by norm_num)] at h
  linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 10000)]

end OAI.NumberTheory.ABC.Effective.Params
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SmallMasks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiny masks for folding

* Basic facts on reduction of masks.
* Integer residue mod ℓ^s ≤ exp X²
* Bounds on hub-scale boxes and reduced masks.

The notations here help keep the folding construction separate from
the proof of the bridge.
-/

section

namespace OAI.NumberTheory.ABC.Effective.Params
open ABC Decoder Transport Fold Real

variable (p : Params)

lemma modulus_small (ℓ : p.primes) :
    ((ℓ.val ^ p.s : ℕ) : ℝ) ≤ exp (p.X ^ 2) := by
  rw [Nat.cast_pow]
  calc
    _ ≤ (p.H ^ 100) ^ p.s := pow_le_pow_left₀ (by positivity) (p.prime_hi_q842 ℓ) _
    _ ≤ exp (p.X ^ 2) := by
      rw [← log_le_iff_le_exp (by have := p.H_pos_q842; positivity),
        log_pow, log_pow, ← mul_assoc, mul_comm _ (↑(100 : ℕ) : ℝ), sq p.X]
      have : (↑(100 : ℕ) : ℝ) * p.s ≤ p.X := by
        calc
          _ ≤ (p.s : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (Nat.cast_nonneg _)
          _ ≤ p.k := (pow_le_pow_right₀ p.one_le_s (by decide)).trans p.s_pow
          _ ≤ p.X := p.k_le_X_q842
      exact mul_le_mul_of_nonneg_left p.log_H (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right this p.X_pos_q842.le)

lemma small_mod_q842_oai (ℓ : p.primes) (z : ℤ) :
    |((z % (ℓ.val ^ p.s : ℕ) : ℤ) : ℝ)| ≤ exp (p.X ^ 2) := by
  refine le_trans ?_ (p.modulus_small ℓ)
  have h : 0 < ((ℓ.val ^ p.s : ℕ) : ℤ) := by exact_mod_cast pow_pos (p.prime_q842 ℓ).pos p.s
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans
    (Int.emod_lt_of_pos z h).le

end OAI.NumberTheory.ABC.Effective.Params
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Params.small_mod_q842_oai := @OAI.NumberTheory.ABC.Effective.Params.small_mod_q842_oai
