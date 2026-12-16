-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:58:56.446252+00:00
-- url     : https://prove2.me/submissions/aa538fc0-f9bd-4371-8544-82d63779cffa

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_01.hex_87.Def_OAIQ841OZ010

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.localMean_const _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.mean_arch _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

attribute [local instance] primes_fact

section
variable (p : Option Nat.Primes)

lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

end

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl

@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]

end Emb

end

end OAI.NumberTheory.Transcendence.Arith
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_sub (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v - g v) = mean K f - mean K g := map_sub _ f g

lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

end LowRank
end rank

section small

variable [NormedField K]

namespace MatSmall

theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i

end MatSmall
end small

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Rank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared matrix rank lemmas

* Detection of rank by minors
* Invariance by field extension
* Sylvester's rank inequality

`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).
-/

section

namespace Matrix

variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]

/-- Rank is invariant by field extension. -/
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)

end Matrix
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Factor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank factorizations

* Factor a matrix through scalars indexed by any finite set of sufficient size
  (`LowRank.factor`, and `LowRank.factor_small` controlling the factors).
* Select a maximal minor; both corresponding row and column expansions
  have coefficients bounded by 1.
* Rank lower bound witness: a two-sided operation producing an identity.
* The `basisMap` for an index function and extensions by zero.
* Applications to block diagonals.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section rank

variable [Field K] [Fintype n] [Fintype p]

variable [Fintype m]

variable {r : ℝ}

theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]

end rank

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

/-! ## Additional lemmas -/
open MvPolynomial

variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_SplitPower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split powers

Coordinates for the degree-`j` term of `(a+t*b)^{⊗ n}`. These are used for vanishing
to high multiplicity against an integral linear functional.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset

section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient expansion over subsets. -/
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← _root_.map_prod C, ← _root_.map_prod C,
    ← _root_.map_mul C, mul_comm, coeff_C_mul_X_pow]

lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j

lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp

lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]

lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]

end SplitPower

section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}

lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl

lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]

lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]

lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]

lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}

lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))

lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]

lemma map_iff (φ : R →+* S) (hi : Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b := by
  refine ⟨fun h j hj ↦ hi ?_, fun h ↦ h.map _⟩
  rw [map_splitDot, h j hj, map_zero]

lemma smul_right (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ a (z • b) := by
  intro j hj
  rw [splitDot_smul_right, h j hj, mul_zero]

end PairVanishes
end SplitDot

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_SplitPowerEval
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specialization and elementary size bounds for split powers

In particular for families of pairs polynomial in parameters, vanishing can be checked
on an infinite grid (e.g., roots of unity), and propagated by Zariski closure.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I : Type*} {n : ℕ}

namespace PairVanishes

variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial

lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj

lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj

end PairVanishes

open Finset

/-! ## Polynomial identities -/

open Polynomial

variable [Finite I]

section
variable {R : Type*} [CommRing R]

lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]

lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]

lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]

/-- Expansion also in the direction argument. -/
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← _root_.map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]

end

/-- Prepare to translate by `e` using the vanishing hypothesis along `b+t*e`. -/
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> first | (with_reducible_and_instances rfl) | (funext <;> simp)
  exact mul_comm _ _

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_SplitPowerLocal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates for split powers

The main estimate: if `f` vanishes to high order at a pair, and a small perturbation is
added to its base point, then `f` remains small through somewhat fewer terms. We gain
the smallness of the perturbation raised to the number of terms lost.

All bounds are in natural log scale. The parameter `c` below is 1 in archimedean estimates,
and may be 0 in nonarchimedean estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Finset

variable {K : Type*} [NormedField K] {c : ℝ}

namespace ArchCost

lemma nonneg (h : ArchCost K c) : 0 ≤ c := by rcases h with rfl | ⟨rfl, _⟩ <;> norm_num

lemma cast (h : ArchCost K c) {z : ℤ} {B : ℝ} (hz : |(z : ℝ)| ≤ exp B) :
    ‖(z : K)‖ ≤ exp (c * B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · rw [one_mul]
    apply le_trans _ hz
    simpa [Int.norm_eq_abs] using norm_zsmul_le z (1 : K)
  · simpa using IsUltrametricDist.norm_intCast_le_one K z

lemma sum (h : ArchCost K c) {ι : Type*} {s : Finset ι} {x : ι → K} {D B : ℝ}
    (hs : s.card ≤ exp D) (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∑ i ∈ s, x i‖ ≤ exp (c * D + B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · apply (norm_sum_le_of_le s hx).trans
    simpa [Real.exp_add] using mul_le_mul_of_nonneg_right hs (Real.exp_pos B).le
  · simpa using
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos B).le hx

lemma add (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x+y‖ ≤ exp (c + B) := by
  let z : Fin 2 → K := ![x,y]
  have h' := h.sum (s := univ) (x := z) (D := 1) (B := B)
    (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (by intro i _; fin_cases i <;> simpa [z])
  simpa [z, Fin.sum_univ_two] using h'

lemma sub (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x-y‖ ≤ exp (c + B) := by
  rw [sub_eq_add_neg]
  exact h.add hx (by simpa using hy)

end ArchCost

lemma expbound_mul {x y : K} {B C : ℝ} (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp C) :
    ‖x*y‖ ≤ exp (B+C) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

lemma expbound_prod {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∏ i ∈ s, x i‖ ≤ exp (s.card * B) := by
  rw [norm_prod, Real.exp_nat_mul, ← prod_const]
  exact Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) hx

private lemma expbound_weaken {x : K} {A B : ℝ}
    (hx : ‖x‖ ≤ exp A) (h : A ≤ B) : ‖x‖ ≤ exp B :=
  hx.trans (Real.exp_le_exp.mpr h)

open Polynomial

private lemma powerset_bound {n : ℕ} (s : Finset (Fin n)) (j : ℕ) :
    ((s.powersetCard j).card : ℝ) ≤ exp n := by
  have hc : s.card ≤ n := by simpa using card_le_card (subset_univ s)
  have h : (s.powersetCard j).card ≤ 2^n := by
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) hc)
  apply (show ((s.powersetCard j).card : ℝ) ≤ 2^n by exact_mod_cast h).trans
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) n

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Local step. The error allowance is relative to the upper bound `H`, which helps
absorb archimedean losses in preprocessing the error. -/
lemma norm_splitDot_step [Infinite K] (hc : ArchCost K c)
    {f : (Fin n → I) → ℤ} {a b e : I → K} {D F θ θ' H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (ha : ∀ i, ‖a i‖ ≤ exp H)
    (hb : ∀ i, ‖b i‖ ≤ exp H)
    (hP : 0 ≤ P)
    (he : ∀ i, ‖e i‖ ≤ exp (H-P))
    (hvan : 0 < P → ∀ t : K, PairVanishes f θ' (a - e) (b + t • e))
    {j : ℕ} (hj : (j : ℝ) ≤ θ*n) :
    ‖splitDot f j a b‖ ≤ exp ((c * (D + F + 4) + H - (θ'-θ)*P)*n) := by
  let B := (c + H - (θ'-θ)*P) * n
  have hsub (x) : ‖(a-e) x‖ ≤ exp (c + H) :=
    hc.sub (ha x) (expbound_weaken (he x) (sub_le_self _ hP))
  rw [show a = a-e+e from (sub_add_cancel ..).symm, splitDot_translate]
  apply expbound_weaken (hc.sum (D := n) (B := c*(n*D) + (c*n + (c*n + (c*(F*n)+B))))
    (by simpa using Real.add_one_le_exp n) ?_)
  · unfold B; apply le_of_eq; ring
  intro k hk
  by_cases hk' : 0 < P ∧ (k : ℝ) ≤ θ'*n
  · rw [PairVanishes.rev_dir (hvan hk'.1) k hk'.2, coeff_zero, norm_zero]
    exact (Real.exp_pos _).le
  simp only [coeff_splitDot, Finset.mul_sum, Finset.sum_mul]
  have hd : ((univ : Finset (Fin n → I)).card : ℝ) ≤ exp (n*D) := by
    simpa [Fintype.card_fun, Real.exp_nat_mul] using pow_le_pow_left₀
      (Nat.cast_nonneg _) hD n
  refine hc.sum hd fun i _ ↦ hc.sum (powerset_bound ..) fun s hs ↦
    hc.sum (powerset_bound ..) fun t ht ↦ expbound_mul (hc.cast (hf i)) ?_
  apply expbound_weaken (expbound_mul (expbound_mul
    (expbound_prod fun _ _ ↦ hb _) (expbound_prod fun _ _ ↦ he _))
    (expbound_prod fun _ _ ↦ hsub _))
  obtain ⟨hs, hks⟩ := mem_powersetCard.mp hs
  obtain ⟨ht, hjt⟩ := mem_powersetCard.mp ht
  rw [card_sdiff_of_subset ht, card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card ht), Nat.cast_sub (card_le_card hs), hks, hjt,
    card_univ, Fintype.card_fin]
  have hgain : (θ'-θ)*n*P ≤ ((k:ℝ)-j)*P := by
    rcases hP.eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hk'' : θ'*n < (k:ℝ) := lt_of_not_ge fun h ↦ hk' ⟨hpos,h⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hj,hk'']) hP
  unfold B
  linarith only [hgain, mul_nonneg hc.nonneg (Nat.cast_nonneg (α:=ℝ) k)]

/-- Archimedean separation. A pair with base `a` and direction `Y-a` vanishing to
high order stays a definite distance from an integer point `Y` on which the form does not
vanish. Equivalently the direction may be taken to be `Y`, by `PairVanishes.add_base`. -/
lemma PairVanishes.far {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ} {Y : I → ℤ}
    (h : PairVanishes f θ a ((fun i ↦ (Y i : ℂ)) - a))
    {D F H P : ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hY : ∀ i, |(Y i : ℝ)| ≤ exp H)
    (hne : splitDot f 0 Y 0 ≠ 0)
    (hP : 0 ≤ P) (hgain : D + F + 4 + H < θ*P) :
    ¬ (∀ i, ‖(Y i : ℂ) - a i‖ ≤ exp (H-P)) := by
  intro he
  let y := (Int.castRingHom ℂ) ∘ Y
  have hy (i) : ‖y i‖ ≤ exp H := by simpa [y] using hY i
  have hv (_ : 0 < P) (t : ℂ) : PairVanishes f θ (y-(y-a)) (0 + t • (y-a)) := by
    rw [sub_sub_cancel, zero_add]
    exact h.smul_right _
  have hlo : 1 ≤ ‖splitDot f 0 y 0‖ := by
    rw [show (0 : I → ℂ) = (Int.castRingHom ℂ) ∘ (0 : I → ℤ) by ext; simp,
      ← map_splitDot, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  apply not_lt_of_ge hlo
  apply lt_of_le_of_lt <| norm_splitDot_step (θ := 0) (e := y-a)
    (Or.inl rfl) hD hf hy (fun _ ↦ by simpa using (Real.exp_pos H).le)
    hP he hv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith only [hgain]) (by exact_mod_cast hn)

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_SplitPowerStep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The split-power arithmetic step

This is a dual transfer. Each use spends a bit of multiplicity.
No degree or counting of branches, nor limits, enter here. We use this to
implement quantitative transfer rules (e.g., in the single-gate sensor).
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Arith Arith.Emb

theorem ArchCost.emb {K : Type*} [Field K] (v : Emb K) :
    ArchCost (completedAt v.base) (v.arch 1) := by
  unfold arch
  split
  case isTrue => exact Or.inl rfl
  case isFalse h => exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem vanish_adelic {x : K} {H : Emb K → ℝ} (hH : light H) (h : mean K H < 0)
    (hx : ∀ v : Emb K, ‖v.cHom x‖ ≤ exp (H v)) :
    x = 0 := by
  by_contra hx'
  apply not_le.mpr h
  rw [← Emb.product_formula x]
  apply Emb.mean_mono (light_log x) hH
  intro v
  exact (Real.log_le_iff_le_exp (v.abv.pos hx')).mpr (by simpa using hx v)

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Spend multiplicity in return for errors at suitable places. The errors are paid
for in the exponent with multiplicity equal to the budget spent. -/
theorem PairVanishes.step {f : (Fin n → I) → ℤ} {a b : I → K}
    {D F θ θ' : ℝ} {H P : Emb K → ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hP₀ : ∀ v, 0 ≤ P v)
    (ha : ∀ (v : Emb K) i, ‖v.cHom (a i)‖ ≤ exp (H v))
    (hb : ∀ (v : Emb K) i, ‖v.cHom (b i)‖ ≤ exp (H v))
    (hcost : D + F + 4 + mean K H < (θ'-θ)*mean K P)
    (hstep : ∀ v : Emb K, 0 < P v →
      ∃ e, (∀ i, ‖e i‖ ≤ exp (H v - P v)) ∧
        (∀ t : completedAt v.base, PairVanishes f θ' (v.cHom ∘ a - e) (v.cHom ∘ b + t • e))) :
    PairVanishes f θ a b := by
  intro j hj
  have hd := light_arch (K := K) (D+F+4)
  apply vanish_adelic (((hd.add hH).sub (hP.const_mul (θ'-θ))).const_mul n)
  · rw [mean_const_mul, mean_sub, mean_add, mean_arch, mean_const_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) (sub_neg.mpr hcost)
  intro v
  have heq : v.arch (D+F+4) = v.arch 1 * (D+F+4) := by
    unfold arch; split <;> simp
  rw [map_splitDot, mul_comm (n : ℝ), heq]
  by_cases h : 0 < P v
  · obtain ⟨e, he, hv⟩ := hstep v h
    exact norm_splitDot_step (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v) he (fun _ => hv) hj
  · exact norm_splitDot_step (e := 0) (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v)
      (fun _ => by simpa using (Real.exp_pos _).le) (fun h' => (h h').elim) hj

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

/-! ## Wires -/

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_GateAPI
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gate utilities and core multiplicity interface

Including:

* A restriction of a fixed gate can always be effected also by sparse matrices
  (as a function of only the **output** gate format size). In particular one can
  witness failure of polynomial identities on the orbit by sparse short
  parameters, independent of input size.
* Restriction preserves cell decompositions and low-rank corrections.
* Size estimates don't use catalyst budget in `Valid`.
* `Core` interface: a small integer high-multiplicity separator against the
  ideal gate for seams (including rank corrections). Used to build the
  arithmetic sensor.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

namespace Restr
open Matrix

variable {α β K : Type} {p q : Ports}

theorem Sparse.map [Zero K] {L : Type} [Zero L] {d : ℕ} {A : Matrix α β K}
    (h : Sparse d A) {f : K → L} (hf : f 0 = 0) : Sparse d (A.map f) :=
  let ⟨s, hs, h⟩ := h
  ⟨s, hs, fun i j hij => by rw [Matrix.map_apply, h i j hij, hf]⟩

section

variable [Field K]

theorem exists_sparse [Fintype α] [Fintype β] (F : Matrix α β K → Gate q K)
    (hadd : ∀ x y, F (x+y) = F x + F y)
    (hs : ∀ (c : K) x, F (c • x) = c • F x)
    (A : Matrix α β K) :
    ∃ B, F B = F A ∧ Sparse (Fintype.card q.Index) B := by
  classical
  let f : Matrix α β K →ₗ[K] Gate q K := ⟨⟨F, hadd⟩, hs⟩
  let e (i : α × β) := Matrix.single i.1 i.2 (A i.1 i.2)
  have he : ∑ i, e i = A := by
    rw [Fintype.sum_prod_type]
    exact (matrix_eq_sum_single A).symm
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' K (f ∘ e)
  let := Fintype.ofInjective a ha
  have h : f A ∈ Submodule.span K (Set.range ((f ∘ e) ∘ a)) := by
    rw [hspan, ← he, map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨∑ i, c i • e (a i), ?_, Finset.univ.image a, ?_, ?_⟩
  · change f _ = f A
    simp only [map_sum, map_smul]
    exact hc
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    simpa [Gate, Module.finrank_matrix, Ports.Index] using hli.fintype_card_le_finrank
  · intro i j hij
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Matrix.smul_apply]
    suffices e (a k) i j = 0 by rw [this, smul_zero]
    unfold e
    rw [Matrix.single_apply, ite_eq_right]
    exact fun h => hij (Finset.mem_image.mpr ⟨k, hk, Prod.ext h.1 h.2⟩)

theorem exists_allSparse (g : Restr p q K) (M : Gate p K) :
    ∃ k : Restr p q K, k.act M = g.act M ∧ AllSparse (Fintype.card q.Index) k := by
  obtain ⟨a, w, c, b⟩ := g
  have ha := exists_sparse (q := q) (fun z => act ⟨z, w, c, b⟩ M)
  obtain ⟨a', ea, sa⟩ := ha (by simp [act, kronecker, add_kronecker, Matrix.mul_add])
    (by simp [act, kronecker, smul_kronecker]) a
  have hw := exists_sparse (q := q) (fun z => act ⟨a', z, c, b⟩ M)
  obtain ⟨w', ew, sw⟩ := hw (by simp [act, kronecker, kronecker_add, Matrix.mul_add])
    (by simp [act, kronecker, kronecker_smul]) w
  have hc := exists_sparse (q := q) (fun z => act ⟨a', w', z, b⟩ M)
  obtain ⟨c', ec, sc⟩ := hc (by simp [act, kronecker, add_kronecker, Matrix.add_mul])
    (by simp [act, kronecker, smul_kronecker]) c
  have hb := exists_sparse (q := q) (fun z => act ⟨a', w', c', z⟩ M)
  obtain ⟨b', eb, sb⟩ := hb (by simp [act, kronecker, kronecker_add, Matrix.add_mul])
    (by simp [act, kronecker, kronecker_smul]) b
  exact ⟨⟨a', w', c', b'⟩, eb.trans (ec.trans (ew.trans ea)), sa, sw, sc, sb⟩

end

variable {γ δ : Type} {d d' : ℕ} {A : Matrix α β K}

theorem Sparse.transpose [Zero K] (h : Sparse d A) : Sparse d Aᵀ := by
  classical
  rcases h with ⟨s, hs, h⟩
  refine ⟨s.image Prod.swap, Finset.card_image_le.trans hs, fun i j hij =>
    h j i fun hji => hij ?_⟩
  exact Finset.mem_image.mpr ⟨_, hji, rfl⟩

theorem Sparse.kronecker [Semiring K] (h : Sparse d A)
    {B : Matrix γ δ K} (h' : Sparse d' B) :
    Sparse (d*d') (A.kronecker B) := by
  classical
  rcases h with ⟨s, hs, h⟩
  rcases h' with ⟨s', hs', h'⟩
  refine ⟨(s ×ˢ s').image fun z =>
    ((z.1.1, z.2.1), (z.1.2, z.2.2)), Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hs hs'
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  change A i j * B k l = 0
  by_cases ha : (i, j) ∈ s
  · refine mul_eq_zero_of_right _ (h' k l fun hb => hij ?_)
    exact Finset.mem_image.mpr ⟨((i, j), (k, l)), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  · rw [h i j ha, zero_mul]

theorem Sparse.exists_rows [Zero K] (h : Sparse d A) :
    ∃ s : Finset α, s.card ≤ d ∧ ∀ i ∉ s, ∀ j, A i j = 0 := by
  classical
  rcases h with ⟨s, hs, h⟩
  exact ⟨s.image Prod.fst, Finset.card_image_le.trans hs,
    fun i hi j => h i j fun hij => hi (Finset.mem_image.mpr ⟨_, hij, rfl⟩)⟩

end Restr

open MatrixApprox
variable {p q r : Ports} {K L : Type} {s : Target}

/-! ## Restricting gates -/

namespace Restr

theorem AllSparse.map [Zero K] [Zero L] {d : ℕ} {g : Restr p q K}
    (h : AllSparse d g) {f : K → L} (hf : f 0 = 0) : AllSparse d (g.map f) :=
  ⟨h.a.map hf, h.w.map hf, h.c.map hf, h.b.map hf⟩

section
variable [Semiring K]

theorem act_add (g : Restr p q K) (M N : Gate p K) :
    g.act (M+N) = g.act M + g.act N := by
  simp [act, Matrix.mul_add, Matrix.add_mul]

theorem act_sum {ι : Type*} (g : Restr p q K) (s : Finset ι) (M : ι → Gate p K) :
    g.act (∑ i ∈ s, M i) = ∑ i ∈ s, g.act (M i) := by
  simp [act, Matrix.mul_sum, Matrix.sum_mul]

theorem act_map [Semiring L] (g : Restr p q K) (M : Gate p K) (f : K →+* L) :
    (g.act M).map f = (g.map f).act (M.map f) := by
  ext
  simp [act, map, Matrix.mul_apply]

end

theorem act_sub [Ring K] (g : Restr p q K) (M N : Gate p K) :
    g.act (M-N) = g.act M - g.act N := by simp [act, Matrix.mul_sub, Matrix.sub_mul]

theorem act_lowRank [Field K] (g : Restr p q K) {M : Gate p K} {d : ℝ} (h : LowRank d M) :
    LowRank d (g.act M) :=
  (h.mul_left _).mul_right _

theorem comp_act [CommSemiring K] (g : Restr q r K) (h : Restr p q K) (M : Gate p K) :
    (g.comp h).act M = g.act (h.act M) := by
  simp [act, comp, Matrix.kronecker, Matrix.mul_kronecker_mul, Matrix.mul_assoc]

end Restr

/-! ## Cell realizations as data -/

variable {u : CellShape}

namespace CellData

theorem matrix_apply [Semiring K] (d : CellData p u K) (c b a w) :
    d.matrix (c, b) (a, w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, d.a a i x * d.c c j y * d.d i j v * d.e b w x y v := by
  simp only [matrix, Matrix.sum_apply, term, Matrix.of_apply]

theorem matrix_cell [Semiring K] (d : CellData p u K) : IsCell u d.matrix :=
  ⟨_, _, _, _, d.matrix_apply⟩

variable [CommSemiring K]

theorem term_restrict (d : CellData p u K) (g : Restr p q K) (i j x y v) :
    g.act (d.term i j x y v) = (d.restrict g).term i j x y v := by
  apply Matrix.ext
  rintro ⟨c, b⟩ ⟨a, w⟩
  simp only [Restr.act, term, restrict, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem matrix_restrict (d : CellData p u K) (g : Restr p q K) :
    g.act d.matrix = (d.restrict g).matrix := by
  simp only [matrix, Restr.act_sum, term_restrict]

end CellData

theorem IsCell.exists_data [Semiring K] {M : Gate p K} (h : IsCell u M) :
    ∃ d : CellData p u K, M = d.matrix := by
  obtain ⟨a, c, d, e, h⟩ := h
  refine ⟨⟨a, c, d, e⟩, Matrix.ext ?_⟩
  rintro ⟨_, _⟩ ⟨_, _⟩
  rw [CellData.matrix_apply, h]

theorem IsCell.act [CommSemiring K] {M : Gate p K} (h : IsCell u M) (g : Restr p q K) :
    IsCell u (g.act M) := by
  obtain ⟨d, rfl⟩ := h.exists_data
  rw [CellData.matrix_restrict]
  exact CellData.matrix_cell _

theorem Seam.act [CommSemiring K] {M : Gate p K} (h : Seam s M) (g : Restr p q K) :
    Seam s (g.act M) := by
  obtain ⟨ι, inst, u, N, hu, hN, rfl⟩ := h
  exact ⟨ι, inst, u, _, hu, fun i => (hN i).act g, g.act_sum _ N⟩

namespace Target
/-! ## Sizing -/

variable (s) in
theorem map_ideal [Semiring K] [Semiring L] (f : K →+* L) :
    (s.ideal K).map f = s.ideal L := by
  classical
  ext
  simp [ideal, apply_ite f]

variable (s)

theorem bits_I : bits s.I = s.bitI := bits_eq _
theorem bitI_nonneg : 0 ≤ s.bitI := s.bits_I ▸ bits_nonneg _

theorem bits_X : bits s.X = s.bitX := bits_eq _
theorem bitX_nonneg : 0 ≤ s.bitX := s.bits_X ▸ bits_nonneg _

theorem bits_Y : bits s.Y = s.bitY := bits_eq _

theorem bits_Z : bits s.Z = s.bitZ := bits_eq _
theorem M_le_N : s.M ≤ s.N := le_add_of_nonneg_left s.bitI_nonneg

namespace Admissible
variable {s} (h : s.Admissible)
include h

theorem z : Nonempty s.Z :=
  h.read.elim fun x => ⟨s.add x x⟩

theorem R_ge : 10 ≤ s.R := h.slack.trans h.slack_le
theorem R_pos : 0 < s.R := lt_of_lt_of_le (by norm_num) h.R_ge
theorem L_ge : 10 ≤ s.L := h.R_ge.trans h.excess_le
theorem L_pos : 0 < s.L := lt_of_lt_of_le (by norm_num) h.L_ge
theorem C_le_L : s.C ≤ s.L := h.slack_le.trans h.excess_le
theorem M_le_L : s.M ≤ s.L := s.M_le_N.trans h.state

theorem bit_W : bits s.ports.W = s.M := by
  have := h.read
  have := h.swap
  simp [bits_prod, s.bits_X, s.bits_Y, M]

theorem bit_A : bits s.ports.A = s.N := by
  have := h.idle
  have := h.read
  have := h.swap
  simp [bits_prod, s.bits_I, s.bits_X, s.bits_Y, M, N]

theorem bit_C : bits s.ports.C = s.N := h.bit_A

theorem bit_B : bits s.ports.B ≤ s.M + s.C := by
  have := h.z
  have := h.swap
  simp only [bits_prod, s.bits_Z, s.bits_Y, M]
  linarith [h.expansion]

theorem card_columns :
    (Fintype.card (s.ports.A × s.ports.W) : ℝ) ≤ (2:ℝ) ^ (2*s.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  rw [← bits_le_iff, bits_prod, h.bit_A, h.bit_W]
  linarith [h.state, h.M_le_L]

theorem card_index :
    (Fintype.card s.ports.Index : ℝ) ≤ (2:ℝ) ^ (5*s.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  have := h.z
  rw [← bits_le_iff]
  unfold Ports.Index
  rw [bits_prod, bits_prod, bits_prod s.ports.A s.ports.W, h.bit_C, h.bit_W]
  linarith [h.state, h.M_le_L, h.C_le_L, h.bit_B]

theorem R_large : 5000 ≤ s.R := by
  calc
    5000 ≤ 1000*s.C / 2 := by linarith [h.slack]
    _ ≤ s.γ * (s.bitX + 2*s.bitY - s.ν - 2*s.τ) / 2 := by linarith [h.gap]
    _ ≤ s.γ * s.M := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by
        unfold M; linarith [s.bitX_nonneg, h.cells, h.slants]) h.slope_pos.le
    _ ≤ _ := h.excess

end Admissible
end Target

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Transfer
attribute [-instance] _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic transfer in the sensor

We implement all the rules of the single-gate game from just the multiplicity core.
Work in dual form: we keep one integral functional fixed. Defeat of a gate will
mean it passes all the corresponding multiplicity tests after restriction to target
size, with allowed rank corrections.

* Field passage and closedness are free, because parameters can be moved polynomially.
* The arithmetic transfer rule is now the split-power step with multiplicity as fuel.
  To avoid any dependence on raw format sizes or heights of test parameters:
  (1) after fixing the gate we can sparsify the restriction (even if other
  continuations don't implement the same restrictions anymore!); and
  (2) it suffices to test on roots of unity.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open _root_.OAI.NumberTheory.Transcendence.Tensor.Dual MatrixApprox

namespace Impl
variable {p q : Ports} {K L : Type} {n : ℕ} {f : (Fin n → q.Index) → ℤ}
  {θ θ' r r' : ℝ}

lemma asFn_map (A : Gate q K) (φ : K → L) :
    φ ∘ A.asFn = Gate.asFn (p := q) (A.map φ) := rfl

lemma restrict_map_twice {R : Type} (g : Restr p q K) (φ : K → L) (ψ : L → R) :
    (g.map φ).map ψ = g.map (ψ ∘ φ) := rfl

section
variable [Field K] [Field L] {M X : Gate p K}

lemma Loses.mono (h : Loses f θ' r' M) (hθ : θ ≤ θ') (hr : r ≤ r') :
    Loses f θ r M :=
  fun g X hX B => (h g X (hX.mono hr) B).mono hθ

lemma Loses.restrict (h : Loses f θ r M) {p' : Ports} (g : Restr p p' K) :
    Loses f θ r (g.act M) := by
  intro k X hX
  rw [← Restr.comp_act]
  exact h _ _ hX

lemma Loses.add (h : Loses f θ (r+r') M) (hX : LowRank r' X) :
    Loses f θ r (M + X) := by
  intro g Y hY
  rw [Restr.act_add, add_assoc, add_comm _ Y]
  exact h _ _ (hY.add (g.act_lowRank hX))

open MvPolynomial

lemma loses_zcl (h : M.asFn ∈ zcl (Gate.asFn '' {N | Loses f θ r N})) :
    Loses f θ r M := by
  intro g Y hY B
  let P : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => MvPolynomial.X (i,j)
  let a := Gate.asFn ((g.map C).act P + Y.map C)
  let b := Gate.asFn (p := q) (B.map (C (σ := p.Index)))
  have eva (N : Gate p K) : eval N.asFn ∘ a = Gate.asFn (g.act N + Y) := by
    have eC : eval N.asFn ∘ C = id := by ext; simp
    have eP : P.map (eval N.asFn) = N := by ext; simp [P, Gate.asFn]
    unfold a
    rw [asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
      restrict_map_twice, Matrix.map_map, eC, eP]
    rfl
  have evb (x : p.Index → K) : eval x ∘ b = B.asFn := by ext; simp [b, Gate.asFn]
  rw [← eva, ← evb M.asFn]
  refine PairVanishes.of_zcl _ _ ?_ h
  rintro _ ⟨N,hN,rfl⟩
  rw [eva, evb]
  exact hN g Y hY B

/-- It suffices to use sparsified restrictions, rank factorizations of controlled
inner size, and replacement of all nonzero parameters by elements of an infinite
set in the ground field. -/
lemma loses_grid (φ : K →+* L) {S : Set K} (hS : S.Infinite)
    (h : ∀ (g : Restr p q L), g.AllSparse (Fintype.card q.Index) →
      ∀ m : ℕ, m ≤ Fintype.card (q.A × q.W) → (m : ℝ) ≤ r →
        ∀ (U : Matrix (q.C × q.B) (Fin m) L) (V : Matrix (Fin m) (q.A × q.W) L) (B : Gate q L)
          (z : L → K), z 0 = 0 → (∀ x, z x = 0 ∨ z x ∈ S) →
          PairVanishes f θ
            (Gate.asFn ((g.map z).act M + U.map z * V.map z))
            (Gate.asFn (p := q) (B.map z))) :
    Loses (p := p) f θ r (M.map φ) := by
  classical
  intro k Y hY B
  obtain ⟨g, eg, sg⟩ := k.exists_allSparse (M.map φ)
  obtain ⟨U,V,eY⟩ := factor_rank Y
  let z (x : L) : MvPolynomial L K := if x = 0 then 0 else MvPolynomial.X x
  have hp : PairVanishes f θ
      (Gate.asFn ((g.map z).act (M.map C) + U.map z * V.map z))
      (Gate.asFn (p := q) (B.map z)) := by
    apply PairVanishes.of_grid _ (fun _ => hS)
    intro x hx
    have em : (M.map C).map (eval x) = M := by ext; simp
    rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
      restrict_map_twice, em, Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map]
    apply h g sg _ Y.rank_le_card_width hY U V B _ (by simp [z])
    intro i
    by_cases hi : i = 0
    · left; simp [z, hi]
    · right; simpa [z, hi] using hx i
  have hv := hp.map (eval₂Hom φ id)
  have ez : eval₂Hom φ id ∘ z = id := by
    ext i
    by_cases hi : i = 0 <;> simp [z, hi]
  have em : (M.map C).map (eval₂Hom φ (id : L → L)) = M.map φ := by ext; simp
  rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
    restrict_map_twice, em, Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map,
    ez] at hv
  rw [← eg, ← eY]
  exact hv

lemma low_prod {m : ℕ} (U : Matrix (q.C × q.B) (Fin m) K) (V : Matrix (Fin m) (q.A × q.W) K)
    (hr : (m : ℝ) ≤ r) : LowRank r (U*V) :=
  (LowRank.mul U V).mono (by simpa)

lemma loses_map [Infinite K] (φ : K →+* L) :
    Loses (p := p) f θ r (M.map φ) ↔ Loses f θ r M := by
  constructor
  · intro h g Y hY B
    apply (PairVanishes.map_iff φ φ.injective).mp
    rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map]
    exact h _ _ (hY.map φ) _
  · intro h
    apply loses_grid φ (Set.infinite_univ)
    intro g _ m _ hr U V B z _ _
    exact h _ _ (low_prod _ _ hr) _

end

/-! ## Estimates at one place -/

open Real (exp)
open Matrix

section
variable [NormedField K] {α β γ δ : Type} {c D a b : ℝ} {d : ℕ}

lemma small_kron {A : Matrix α β K} {B : Matrix γ δ K}
    (hA : MatSmall 0 A) (hB : MatSmall 0 B) : MatSmall 0 (A.kronecker B) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  exact (add_zero (0 : ℝ)) ▸ expbound_mul (hA i j) (hB k l)

lemma small_right [Fintype β] (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall a A) (hB : MatSmall 0 B)
    (h : Restr.Sparse d B) : MatSmall (c * D + a) (A*B) := by
  obtain ⟨s,hs,h⟩ := h.exists_rows
  intro i j
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ s)]
  · apply hc.sum ((Nat.cast_le.mpr hs).trans hd)
    intro k _
    simpa only [add_zero] using expbound_mul (hA i k) (hB k j)
  · intro k _ hk
    rw [h k hk, mul_zero]

lemma small_left [Fintype β] (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall 0 A) (hB : MatSmall b B)
    (h : Restr.Sparse d A) : MatSmall (c * D + b) (A*B) := by
  simpa using (small_right hc hd hB.transpose hA.transpose h.transpose).transpose

lemma small_prod [Fintype β] (hc : ArchCost K c) (hd : (Fintype.card β : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall 0 A) (hB : MatSmall 0 B) :
    MatSmall (c * D) (A*B) := by
  intro i j
  rw [Matrix.mul_apply, ← add_zero (c*D), ← add_zero (0 : ℝ)]
  exact hc.sum (by simpa) (fun k _ => expbound_mul (hA i k) (hB k j))

lemma small_map {z : L → K} (hz : ∀ x, ‖z x‖ ≤ exp 0) (A : Matrix α β L) :
    MatSmall 0 (A.map z) := fun _ _ => hz _

variable [Zero L] {z : L → K} {g : Restr p q L} {N : Gate p K}

lemma small_res (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D) (sg : g.AllSparse d)
    (hz₀ : z 0 = 0) (hz : ∀ x, ‖z x‖ ≤ exp 0)
    (hN : MatSmall a N) :
    MatSmall (c*(4*D) + a) ((g.map z).act N) := by
  have hd₂ : ((d*d : ℕ) : ℝ) ≤ exp (D+D) := by
    rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hd hd (Nat.cast_nonneg _) (Real.exp_pos _).le
  have sg' := sg.map hz₀
  have hcb := small_kron (small_map hz g.c) (small_map hz g.b)
  have haw := small_kron (small_map hz g.a) (small_map hz g.w)
  rw [show c*(4*D)+a = c*(D+D)+(c*(D+D)+a) by ring]
  exact small_right hc hd₂ (small_left hc hd₂ hcb hN (sg'.c.kronecker sg'.b)) haw
    (sg'.a.kronecker sg'.w)

lemma small_input (hc : ArchCost K c) (hD : 0 ≤ D) (hd : (d : ℝ) ≤ exp D) (sg : g.AllSparse d)
    (hz₀ : z 0 = 0) (hz : ∀ x, ‖z x‖ ≤ exp 0)
    {m : ℕ} (U : Matrix (q.C × q.B) (Fin m) L) (V : Matrix (Fin m) (q.A × q.W) L)
    (hm : (m : ℝ) ≤ exp D)
    (ha : 0 ≤ a) (hN : MatSmall a N) :
    MatSmall (c*(1+4*D) + a) ((g.map z).act N + U.map z * V.map z) := by
  have h₁ := small_res hc hd sg hz₀ hz hN
  have h₂ := small_prod hc (D := D) (by simpa) (small_map hz U) (small_map hz V)
  have hl : c*D ≤ c*(4*D) + a := by linarith [mul_nonneg hc.nonneg hD]
  rw [show c*(1+4*D)+a = c+(c*(4*D)+a) by ring]
  exact fun i j => hc.add (h₁ i j) (h₂.mono hl i j)

end

/-! ## Transfer -/

open Arith Arith.Emb

lemma root_short (v : Emb qbar) {z : L → qbar} (hz : ∀ x, z x = 0 ∨ IsOfFinOrder (z x)) (x : L) :
    ‖(v.cHom ∘ z) x‖ ≤ exp 0 := by
  rw [Real.exp_zero]
  rcases hz x with h | h
  · simp [h]
  · exact (v.cHom.toMonoidHom.isOfFinOrder h).norm_eq_one.le

lemma arch_scale (v : Emb qbar) (a : ℝ) : v.arch a = v.arch 1 * a := by
  unfold arch; split <;> simp

lemma loses_step {M : Gate p qbar} {H P : Emb qbar → ℝ}
    {D F : ℝ} (hD : 0 ≤ D) (hd : (Fintype.card q.Index : ℝ) ≤ exp D)
    (hd' : (Fintype.card (q.A × q.W) : ℝ) ≤ exp D)
    (hn : 0 < n) (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : D + F + 4 + (1 + 4*D + mean qbar H) < (θ'-θ) * mean qbar P)
    (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
    (hstep : ∀ v : Emb qbar, 0 < P v →
      ∃ N : Gate p _, Loses f θ' r N ∧ MatSmall (-P v) (M.map v.cHom - N)) :
    Loses f θ r M := by
  suffices Loses (p := p) f θ r (M.map (RingHom.id _)) from this
  apply loses_grid _ (infinite_roots _)
  intro g sg m hm hr U V B z hz₀ hz
  have hm' := (Nat.cast_le.mpr hm).trans hd'
  have h0 (v : Emb qbar) : (v.cHom ∘ z) 0 = 0 := by simp [hz₀]
  have ein (v : Emb qbar) :
      v.cHom ∘ Gate.asFn ((g.map z).act M + U.map z * V.map z) =
        Gate.asFn ((g.map (v.cHom ∘ z)).act (M.map v.cHom) +
          U.map (v.cHom ∘ z) * V.map (v.cHom ∘ z)) := by
    rw [asFn_map, Matrix.map_add _ (map_add _), Restr.act_map, Matrix.map_mul]
    rfl
  apply PairVanishes.step (θ' := θ') hn hd hf ((light_arch (1+4*D)).add hH) hP hP₀
  · intro v i
    rw [← Function.comp_apply (f := v.cHom), ein, arch_scale]
    exact small_input (ArchCost.emb v) hD hd sg (h0 v) (root_short v hz) U V hm'
      (hH₀ v) (hheight v) i.1 i.2
  · intro v i
    exact (root_short v hz _).trans (Real.exp_le_exp.mpr
      (add_nonneg (v.arch_nonneg (by positivity)) (hH₀ v)))
  · rw [mean_add, mean_arch]; exact hcost
  intro v hv
  obtain ⟨N,hN,herr⟩ := hstep v hv
  rw [ein]
  let k := g.map (v.cHom ∘ z)
  let X : Gate q _ := U.map (v.cHom ∘ z) * V.map (v.cHom ∘ z)
  let E := k.act (M.map v.cHom - N)
  refine ⟨E.asFn, ?_, fun t => ?_⟩
  · have he := small_res (ArchCost.emb v) hd sg (h0 v) (root_short v hz) herr
    have hl : v.arch 1 * (4*D) + -P v ≤ v.arch (1+4*D) + H v - P v := by
      rw [arch_scale _ (1+4*D)]
      linarith only [hH₀ v, v.arch_nonneg zero_le_one]
    exact fun i => he.mono hl i.1 i.2
  · have ee : Gate.asFn (k.act (M.map v.cHom) + X) - E.asFn =
        Gate.asFn (k.act N + X) := by
      change Gate.asFn (_ - k.act _) = _
      congr 1
      rw [k.act_sub]
      abel
    rw [ee]
    exact hN k X (low_prod _ _ hr) (B.map (v.cHom ∘ z) + t • E)

/-! ## Constants -/

lemma pow_le_exp {a : ℝ} (h : 0 ≤ a) : (2 : ℝ)^a ≤ exp a := by
  calc
    _ ≤ (exp 1)^a := Real.rpow_le_rpow (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) h
    _ = _ := by rw [← Real.exp_mul, one_mul]

lemma fuel_mono (R : ℝ) : Monotone (fuel R) := fun _ _ h =>
  div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma fuel_le {R t : ℝ} (hR : 10 ≤ R) (ht : t ≤ 1) : fuel R t ≤ 1 / R^5 := by
  have h : 0 < R := by linarith
  rw [fuel, div_le_div_iff₀ (by positivity) (by positivity), pow_succ R 5, one_mul, mul_comm _ R]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma fuel_cost {R L H P t t' : ℝ} (hR : 5000 ≤ R) (hL : 10 ≤ L) (hH : 0 ≤ H)
    (hc : R^100*(L+H) ≤ (t'-t)*P) :
    5*L + R^20*L + 4 + (1 + 4*(5*L) + H) < (fuel R t' - fuel R t)*P := by
  have h : 1 ≤ R := by linarith
  have hlo : 26 + R^20 ≤ R^94 := by
    apply le_trans _ (pow_le_pow_right₀ h (show 21 ≤ 94 by decide))
    linarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ R^20 by positivity), one_le_pow₀ (n := 20) h]
  calc
    _ < R^94*(L+H) := by
      linarith only [hL, mul_le_mul_of_nonneg_right hlo (show 0 ≤ L by linarith),
        mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 94) h) hH]
    _ ≤ _ := by
      rw [fuel, fuel, ← sub_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hc]

lemma fuel_gain {R L : ℝ} (hR : 5000 ≤ R) (hL : 10 ≤ L) :
    5*L + R^20*L + 4 + 0 < fuel R 0 * (R^100*L) := by
  have h := fuel_cost hR hL (H := 0) le_rfl (P := R^100*L) (t := -1) (t' := 0) (by simp)
  rw [show fuel R (-1) = 0 by simp [fuel]] at h
  linarith only [hL, h]

/-! ## Separation -/

lemma loses_far {f : (Fin n → q.Index) → ℤ} {Y : Gate q ℤ} {M : Gate q ℂ}
    (h : Loses f θ 0 M)
    {D F P : ℝ} (hd : (Fintype.card q.Index : ℝ) ≤ exp D)
    (hn : 0 < n) (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hne : splitDot f 0 Y.asFn Y.asFn ≠ 0)
    (hY : ∀ i j, |(Y i j : ℝ)| ≤ 1)
    (hP : 0 ≤ P) (hg : D + F + 4 + 0 < θ*P) :
    ¬ MatSmall (-P) (M - Y.map (Int.castRingHom ℂ)) := by
  have hv := h (Restr.id q ℂ) 0 LowRank.zero (Y.map (Int.castRingHom ℂ) - M)
  rw [Restr.id_act, add_zero] at hv
  have hne' : splitDot f 0 Y.asFn 0 ≠ 0 := by simpa [splitDot_zero] using hne
  intro herr
  exact PairVanishes.far hv hn hd hf (fun i => by rw [Real.exp_zero]; exact hY _ _) hne' hP hg
    (fun i => by rw [zero_sub, norm_sub_rev]; exact herr _ _)

end Impl

open Impl
open Real (exp)

/-- It remains to supply the core, independently of any place data. -/
theorem Core.defender {s : Target} (hc : Core s) (hs : s.Admissible) :
    Nonempty (Defender s) := by
  obtain ⟨n, hn, f, hf, hne, hseam⟩ := hc
  have hR := hs.R_pos
  have hL := hs.L_pos
  have hD : 0 ≤ 5*s.L := by positivity
  have hd := hs.card_index.trans (pow_le_exp hD)
  have hd' := hs.card_columns.trans ((pow_le_exp (by positivity)).trans
    (Real.exp_le_exp.mpr (show 2*s.L ≤ 5*s.L by linarith)))
  have hf' (i) := (hf i).trans (pow_le_exp (by positivity))
  exact ⟨{
    defeated := fun t => Loses f (fuel s.R t)
    mono := fun ht hr h => h.mono (fuel_mono _ ht) hr
    restrict := fun g h => h.restrict g
    add_rank := fun h => h.add
    map_iff := fun φ => loses_map φ
    of_mem_zcl := loses_zcl
    step := fun _ _ _ _ _ hH hP hH₀ hP₀ hcost =>
      loses_step hD hd hd' hn hf' hH hP hH₀ hP₀
        (fuel_cost hs.R_large hs.L_ge (Arith.Emb.mean_nonneg hH hH₀) hcost)
    terminal := fun ht hr h g _ hX B =>
      (hseam _ _ B (h.act g) (hX.mono hr)).mono (fuel_le hs.R_ge ht)
    good := by
      intro M h herr
      have hY (i j) : |(s.ideal ℤ i j : ℝ)| ≤ 1 := by
        simp only [Target.ideal, Matrix.of_apply]
        split <;> simp
      exact loses_far h hd hn hf' hne hY (by positivity) (fuel_gain hs.R_large hs.L_ge)
        (by rwa [s.map_ideal])
  }⟩

theorem SensorStrong.assemblyStep_s841_oai [SensorCore] : SensorStrong :=
  ⟨fun s h => (SensorCore.core s h).defender h⟩

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep_s841_oai := @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep_s841_oai
