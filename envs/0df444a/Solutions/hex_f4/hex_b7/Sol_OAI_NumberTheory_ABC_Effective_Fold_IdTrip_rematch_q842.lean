-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.IdTrip.rematch_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:20:34.810955+00:00
-- url     : https://prove2.me/submissions/b8b3185f-60c5-4226-876c-e5c5fef8846e

import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Theorems.hex_a0.hex_cd.Thm_OAI_NumberTheory_ABC_Effective_Fold_IdTrip_trans_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_IdentityTransport
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport

variable {M ι κ : Type} [Mul M] [Fintype ι] [Fintype κ]

namespace IdTrip

variable {P : PacketSys M} {ℓ : ℕ} {x y z : ι → M} {h e h' e' : ℝ}

/-- Constructor using one `DecidableEq` instance. -/
theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : Good P x y R h e) (red_eq : red ℓ R = 1) : IdTrip P ℓ x y h e := by
  refine ⟨R, good, ?_⟩
  intro d'
  obtain rfl : d = d' := Subsingleton.elim _ _
  exact red_eq

theorem reindex (t : IdTrip P ℓ x y h e) (f : κ ≃ ι) :
    IdTrip P ℓ (x ∘ f) (y ∘ f) h e := by
  classical
  obtain ⟨R, ht, hr⟩ := t
  apply mk (ht.reindex f f)
  change (red ℓ R).submatrix f f = _
  rw [hr, Matrix.submatrix_one_equiv]

theorem of_close (P : PacketSys M) (ℓ : ℕ)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdTrip P ℓ x y 0 e := by
  classical
  exact mk (Good.one P close) (red_one ℓ)

/-- Change matched inputs for a repair to target masks determined by the
input mask. Output mismatch costs no more than input mismatch. -/
theorem rematch_q842_oai (f : M → M) (m : Match x y e')
    (t : IdTrip P ℓ y (f ∘ y) h e) :
    IdTrip P ℓ x (f ∘ x) h (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdTrip P ℓ ((f ∘ y) ∘ π) (f ∘ x) 0 e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdTrip P ℓ x (y ∘ π) 0 e' := of_close P ℓ hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  simpa only [zero_add, add_zero] using (there.trans_q842 (t.reindex π)).trans_q842 back

end IdTrip
end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.IdTrip.rematch_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.IdTrip.rematch_q842_oai
