-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.paid
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:19.522249+00:00
-- url     : https://prove2.me/submissions/b71cd6d8-c5ec-4de4-b76e-f15afde6a7eb

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_04.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLt
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_b2.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_db.hex_e2.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_close_family
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_5b.hex_ea.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_family_height
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large
import Theorems.hex_6e.hex_58.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_prec_nonneg
import Theorems.hex_a9.hex_1c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

namespace Stage

variable {K}

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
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

lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩

lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩

lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le

lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v

lemma light.indicator (hf : light f) (s : Set (Emb K)) : light (s.indicator f) := by
  exact hf.mono (fun v ↦ norm_indicator_le_norm_self (s := s) f v)

lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ ite_eq_right hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]

lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ ite_eq_right h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp

lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

section

variable {f g : (K →+* closureAt p) → ℝ}

lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))

@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1

end

variable {f g : Emb K → ℝ}

lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum

lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1

lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)

lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))

lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]

@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ ite_eq_right h)]
  exact localMean_const c

/-! Linearity lemmas in lambda style -/

lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g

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

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)

theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩

@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x

variable (L : IntermediateField ℚ ℂ) [NumberField L]

omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _

end Finite

/-- Every identity neighborhood contains some `GK`, even imposing that its field be
Galois and contain a given number field. -/
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  have hnf : NumberField L := NumberField.of_module_finite ℚ _
  have : IsGalois ℚ L := ⟨⟩
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨_, inferInstance, IsGalois.of_algEquiv (L.equivMap qbar.val),
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩

/-- Every open subgroup is some `GK`. -/
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory


open scoped Often

namespace Often

variable {δ δ' : ℝ} {P P' : GQ → Prop}

lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)

end Often

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.mean_arch _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Agreement of adelic embedding means and Haar measure on Galois clopens

In particular, this gives a convenient way to apply the product formula when
an archimedean or local predicate holds `Often`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory

open scoped Often

namespace Emb

lemma _root_.OAI.NumberTheory.Transcendence.exists_galois_stabilizer {s : Set GQ} (hs : IsClopen s) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      ∀ x ∈ s, ∀ y, x⁻¹ * y ∈ GK K → y ∈ s := by
  obtain ⟨V, hV, hmul⟩ := compact_open_separated_mul_right hs.isClosed.isCompact hs.isOpen
    (Set.Subset.refl s)
  obtain ⟨K, hn, hg, -, hK⟩ := exists_galois_GK_subset ⊥ hV
  refine ⟨K, hn, hg, fun x hx y hy => ?_⟩
  simpa only [mul_inv_cancel_left] using hmul (Set.mul_mem_mul hx (hK hy))

lemma mass_finite_preimage {I : Type} [Fintype I] (f : GQ → I)
    (hf : Function.Surjective f) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (fib : ∀ g g', g⁻¹ * g' ∈ H ↔ f g' = f g) (s : Set I) :
    haarGQ.real (f ⁻¹' s) = ∑ i, s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
  let F (i : I) := {g | f g = i ∧ i ∈ s}
  have union : f ⁻¹' s = ⋃ i, F i := by ext; simp [F]
  have eq (i : I) : MeasurableSet (F i) ∧
      haarGQ.real (F i) = s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
    by_cases hi : i ∈ s
    · obtain ⟨g, rfl⟩ := hf i
      have ei : F (f g) = (g⁻¹ * ·) ⁻¹' H := by
        ext g'
        exact (and_iff_left hi).trans (fib g g').symm
      rw [ei, Set.indicator_of_mem hi, Measure.real_def, measure_preimage_mul]
      exact ⟨(hH.preimage (by fun_prop)).measurableSet, Often.mass_subgroup _ hH⟩
    · simp [F, hi]
  rw [union, measureReal_iUnion_fintype _ (fun i => (eq i).1)]
  · exact Finset.sum_congr rfl fun i _ => (eq i).2
  · exact fun i j hij => Set.disjoint_left.mpr
      fun _ h h' => hij (h.1.symm.trans h'.1)

variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)

lemma cHom_galois (g : GQ) : (galois p κ g).cHom = κ.comp (g : qbar →+* qbar) :=
  congrArg (fun f : qbar →+* completedAt p => f.comp (g : qbar →+* qbar)) (exists_desc p κ).choose_spec

lemma galois_injective : Function.Injective (galois p κ) := by
  intro g g' e
  have eq : (descend p κ).comp (g : qbar →+* qbar) = (descend p κ).comp (g' : qbar →+* qbar) :=
    eq_of_heq (mk.inj e).2
  exact AlgEquiv.ext fun x => (descend p κ).injective (RingHom.congr_fun eq x)

lemma contribution_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    contribution p ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  obtain ⟨K, hn, -, hK⟩ := exists_galois_stabilizer hs
  let i := (inclQbar K).toRingHom
  let f (g : GQ) : K →+* closureAt p := (galois p κ g).hom.comp i
  have sur : Function.Surjective f := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_comp_eq i τ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    exact ⟨g, rfl⟩
  have fib (g g' : GQ) : g⁻¹ * g' ∈ GK K ↔ f g' = f g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    apply forall_congr'
    intro x
    change g.symm (g' (i x)) = i x ↔
      descend p κ (g' (i x)) = descend p κ (g (i x))
    rw [(descend p κ).injective.eq_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have sat : f ⁻¹' (f '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro g ⟨g', hg', e⟩
    exact hK g' hg' g ((fib ..).mpr e.symm)
  let T := (f '' s).indicator fun _ => c
  have eq : (fun σ => (galois p κ '' s).indicator (fun _ => c) ⟨p, σ⟩) =
      fun σ => T (σ.comp i) := by
    funext σ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    change (galois p κ '' s).indicator _ (galois p κ g) = (f '' s).indicator _ (f g)
    have hg : f g ∈ f '' s ↔ g ∈ s := Iff.of_eq (congrArg (g ∈ ·) sat)
    classical
    unfold Set.indicator
    exact if_congr ((galois_injective p κ).mem_set_image.trans hg.symm) rfl rfl
  have ms := mass_finite_preimage f sur _ (isOpen_GK K) fib (f '' s)
  rw [sat, index_GK] at ms
  rw [contribution_apply, eq, localMean_comp i T, Fintype.expect_eq_sum_div_card,
    Finset.sum_div, NumberField.Embeddings.card, ms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, Set.indicator, div_eq_mul_inv]
  split
  · rfl
  · rw [zero_mul, mul_zero]

lemma mean_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    mean qbar ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  rw [← contribution_galois p κ s hs]
  apply mean_eq_of_hasSum
  apply hasSum_single p
  intro b hb
  rw [contribution_apply, ← map_zero (localMean qbar b)]
  congr 1
  funext σ
  apply Set.indicator_of_notMem
  rintro ⟨g, -, e⟩
  exact hb (congrArg Emb.base e.symm)

lemma light_galois (s : Set GQ) (c : ℝ) :
    light ((galois p κ '' s).indicator fun _ => c) := by
  refine ⟨fun b => if b = p then |c| else 0, (hasSum_single p ?_).summable, fun v => ?_⟩
  · exact fun _ h => ite_eq_right h
  · by_cases h : v ∈ galois p κ '' s
    · rw [Set.indicator_of_mem h]
      obtain ⟨g, -, rfl⟩ := h
      simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact ite_nonneg (abs_nonneg _) le_rfl

end Emb

/-- Allocate precision charges supported on a clopen set where a property holds. -/
lemma Often.alloc (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    {P : GQ → Prop} {δ K : ℝ} (h : Often δ P) (hK : 0 ≤ K) :
    ∃ k : Emb qbar → ℝ, Emb.light k ∧ K * δ ≤ Emb.mean qbar k ∧ (∀ v, 0 ≤ k v) ∧
      ∀ v, 0 < k v → k v = K ∧ ∃ g, P g ∧ v = Emb.galois p κ g := by
  obtain ⟨s, hs, hmass, h⟩ := h
  refine ⟨_, Emb.light_galois p κ s K, ?_, fun _ => Set.indicator_nonneg (fun _ _ => hK) _,
    fun v hv => ?_⟩
  · rw [Emb.mean_galois _ _ _ hs]
    exact mul_le_mul_of_nonneg_left hmass hK
  · by_cases hi : v ∈ Emb.galois p κ '' s
    · refine ⟨Set.indicator_of_mem hi _, ?_⟩
      obtain ⟨g, hg, e⟩ := hi
      exact ⟨g, h g hg, e.symm⟩
    · rw [Set.indicator_of_notMem hi] at hv
      exact False.elim (lt_irrefl _ hv)

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem liftUnit (b : Bool) (z : ℝ) (s : Bool) (n d : Nat) (h : Scale z 1 s n d) :
    L b z = K b n d := by
  unfold Scale at h
  rw [h, Lsign, mul_one, K]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i

end MatSmall
end small

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

namespace Layout

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

variable [CommRing R]

/-! ### Instantiation and polynomial presentation -/

variable (e)

variable {e}

/-! ### Some basic API -/

namespace Machine

variable (m : e.Machine R)

lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl

end Machine

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

variable {e : Layout} [CommRing R]

/-! ## Change of rings -/

section Map
variable [CommRing K] (φ : R →+* K)

lemma map_routed {S U V : Type} [DecidableEq S] (p) (A : S → Matrix V U R) :
    (routed p A).map φ = routed p (fun s => (A s).map φ) := by
  ext; simp [routed, apply_ite φ]

lemma map_copied {S I U V : Type} [DecidableEq S] (A : Matrix (I × V) (I × U) R) :
    (copied (S := S) A).map φ = copied (A.map φ) := by
  ext; simp [copied, apply_ite φ]

lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    (readMat M b).map φ = readMat (M.map φ) (φ ∘ b) := by
  simp only [readMat, map_affMat, fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_writeMat (P : Matrix e.B e.B R) :
    (writeMat P).map φ = writeMat (P.map φ) := by
  simp only [writeMat, map_affMat_linear, fromBlocks_map, fromCols_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)]

namespace Machine
variable (m : e.Machine R)

lemma map_scanMat (b a s) :
    (m.scanMat b a s).map φ = (m.map φ).scanMat b a s := by
  rw [scanMat, scanMat, map_readMat]
  congr 1
  · ext; simp [scanM, Machine.map, Control.map, apply_ite φ]; rfl
  · ext
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, scanCarry, map_mul, map_sub,
      map_natCast, map_intCast]
    rfl

lemma map_op (a) : (m.op a).map φ = (m.map φ).op a := by
  cases a with
  | step => rw [op, op, map_copied]; rfl
  | scan => simp_rw [op, map_routed, map_scanMat]
  | write => simp_rw [op, map_routed, map_writeMat]; rfl
  | pulse b =>
    simp_rw [op, map_routed, map_shiftMat]
    congr 1; funext s; congr 1
    cases b <;> (ext; simp [Machine.map])

lemma map_run (li) : (m.run li).map φ = (m.map φ).run li := by
  induction li with
  | nil => exact Matrix.map_one _ (map_zero φ) (map_one φ)
  | cons a li ih => rw [run_cons, run_cons, Matrix.map_mul, map_op, ih]

lemma map_full : m.full.map φ = (m.map φ).full :=
  map_run φ m _

end Machine

variable (w : e.WorldData) (z : e.SampleData)

lemma map_family (σ : qbar →+* R) (t : Param w z → R) :
    (family w z σ t).map φ = family w z (φ.comp σ) (φ ∘ t) := by
  unfold family load Machine.map
  congr 1
  · funext i j; exact MvPolynomial.map_eval₂Hom ..
  · funext v a; ext i j; exact MvPolynomial.map_eval₂Hom ..

lemma eval_polyMachine (σ : qbar →+* K) (t : Param w z → K) :
    (polyMachine w z).map (MvPolynomial.eval₂Hom σ t) = family w z σ t := by
  rw [polyMachine, map_family]
  congr 1 <;> ext <;> simp

lemma family_pack (σ : qbar →+* K) (u v ctl) :
    family w z σ (pack w z u v ctl) = load w z σ u v ctl := rfl

end Map

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]

theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]

/-- For example `k` may be the algebraic numbers and the grid may consist of all roots of
unity. We interpolate over `K`, using the original grid embedded in `K`. -/
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx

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

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

section
variable {G}

theorem defeated.map (h : G.defeated t r M) (φ : K →+* K') :
    G.defeated (p := p) t r (M.map φ) :=
  (G.map_iff φ).mpr h

end

variable {σ : Type}
open MvPolynomial

theorem defeated_eval₂_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x)))
    (φ : K →+* K') (y : σ → K') :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_map_grid φ A.asFn s hs ?_ y
  exact fun x hx => ⟨_,(h x hx).map φ,rfl⟩

/-- Transfer a polynomial family at once. For continuations `Near` a defeated gate,
use `defeated.near`. -/
theorem step_poly (A : Gate p (MvPolynomial σ qbar)) (H P : Emb qbar → ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
    (hheight : ∀ (v : Emb qbar) (x), (∀ i, ‖x i‖ ≤ 1) →
       MatSmall (H v) (A.map (eval₂Hom v.cHom x)))
    (hstep : ∀ (v : Emb qbar), 0 < P v → ∀ x, (∀ i, ‖x i‖ ≤ 1) →
       ∃ N : Gate p _, G.defeated t' r N ∧
         MatSmall (-P v) (A.map (eval₂Hom v.cHom x) - N))
    (φ : qbar →+* K) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.defeated_eval₂_of_grid A (fun _ => {u | IsOfFinOrder u}) (fun _ => infinite_roots qbar)
  intro x hx
  have he (v : Emb qbar) : (A.map (eval x)).map v.cHom =
      A.map (eval₂Hom v.cHom (v.cHom ∘ x)) :=
    Matrix.ext fun i j => (map_eval v.cHom x (A i j)).trans (eval_map _ _ _)
  have hn (v : Emb qbar) (i : σ) : ‖(v.cHom ∘ x) i‖ ≤ 1 :=
    le_of_eq (v.cHom.toMonoidHom.isOfFinOrder (hx i)).norm_eq_one
  refine G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost (fun v => ?_) (fun v hv => ?_)
  · rw [he]; exact hheight v _ (hn v)
  · rw [he]; exact hstep v hv _ (hn v)

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Rect
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]

lemma map_select {S : Type*} [Semiring S] (φ : R →+* S) (f : I → J) :
    (select R f).map φ = select S f := by
  classical
  ext
  simp [select_apply, apply_ite φ]

lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]

lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]

end

end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.act_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.id_act
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

lemma entry_select : e.entry R = select R e.beginIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

lemma exit_select : e.exit R = select R e.endIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

variable {e R}

lemma map_formatted {R' : Type} [CommRing R'] (φ : R →+* R') (A : e.FullMat R) :
    (formatted A).map φ = formatted (A.map φ) := by
  have : (rectified A).map φ = rectified (A.map φ) := by
    simp only [rectified, entry_select, exit_select, Matrix.map_mul, map_select]
  unfold formatted
  rw [← this]
  rfl

lemma formatted_sub (A B : e.FullMat R) :
    formatted (A-B) = formatted A - formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rfl

variable {K : Type} {r a : ℝ}

lemma formatted_small [NormedField K] {A : e.FullMat K}
    (h : MatSmall a A) : MatSmall a (formatted A) := by
  suffices MatSmall a (rectified A) from this.transpose.submatrix _ _
  intro i j
  rw [rectified, entry_select, exit_select]
  by_cases hj : j ∈ Set.range e.beginIdx
  · obtain ⟨j, rfl⟩ := hj
    rw [mul_select_apply, select_mul_apply]
    exact h _ _
  · rw [mul_select_notMem _ _ _ hj]
    simpa using (Real.exp_pos a).le

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

lemma CloseDown.surface (h : CloseDown G t r p A) :
    ∃ X : Gate e.ports K, G.toGame.lost t r X ∧ MatSmall (-p) (formatted A - X) := by
  obtain ⟨_,hc,ha⟩ := h
  exact ⟨_, hc, by rw [← formatted_sub]; exact formatted_small ha⟩

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_pos : 0 < e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@And.right (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@And.right (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) h)))) ((by decide +kernel))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9818_1_4 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec99905_9818_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_4 e ec_h0).2

private theorem ec99905_9818_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_6 e ec_h0).1

private theorem ec99905_9818_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_14 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (ec99905_9818_1_14 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9818_1_14 e)

private theorem ec99905_9818_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_2 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 (ec99905_9818_1_2 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_9818_1_6 e ec_h0).2

private theorem ec99905_9818_1_28 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_14 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (ec99905_9818_1_14 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_17 e ec99905_9818_1_9 ((by decide +kernel))).2

private theorem ec99905_9818_1_34 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9818_1_32)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9818_1_32)) ec99905_9818_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_9818_1_32

private theorem ec99905_9818_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9818_1_37 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9818_1_37 e))) (ec99905_9818_1_37 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_9818_1_37 e)

private theorem ec99905_9818_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9818_1_37 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_41 e).1

private theorem ec99905_9818_1_51 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LT.lt Real Real.instLT (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)

private theorem ec99905_9818_1_55 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_51 e).2.2.2.2

private theorem ec99905_9818_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_51 e).1 ((ec99905_9818_1_28 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_42 e) (ec99905_9818_1_14 e) (ec99905_9818_1_43 e) (ec99905_9818_1_7 e ec_h0))) (ec99905_9818_1_27 e ec_h0)

private theorem ec99905_9818_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9818_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_49 (ec99905_9818_1_135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_46 (ec99905_9818_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e)

private theorem ec99905_9818_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) (ec99905_9818_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 ec99905_9818_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_140 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e)

private theorem ec99905_9818_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_39 (ec99905_9818_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e)

private theorem ec99905_9818_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_35 (ec99905_9818_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e)

private theorem ec99905_9818_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_31 (ec99905_9818_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)

private theorem ec99905_9818_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_29 (ec99905_9818_1_126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e)

private theorem ec99905_9818_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_26 (ec99905_9818_1_125 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e)

private theorem ec99905_9818_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_25 (ec99905_9818_1_121 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)

private theorem ec99905_9818_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_23 (ec99905_9818_1_118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e)

private theorem ec99905_9818_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_21 (ec99905_9818_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)

private theorem ec99905_9818_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_15 ec99905_9818_1_93 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e)

private theorem ec99905_9818_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_10 ec99905_9818_1_72 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e)

private theorem ec99905_9818_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_3 ec99905_9818_1_22 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e)

private theorem ec99905_9818_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) ec99905_9818_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_140 e (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500)) (ec99905_9818_1_164 e)

private theorem ec99905_9818_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9818_1_48 e) (ec99905_9818_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_69 ec99905_9818_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_148 e (ec99905_9818_1_48 e) (ec99905_9818_1_18 e) ec99905_9818_1_69 ec99905_9818_1_88 (ec99905_9818_1_137 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e)) (ec99905_9818_1_153 e)

private theorem ec99905_9818_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) (Nat.add ec99905_9818_1_82 ec99905_9818_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_145 e (ec99905_9818_1_47 e) (ec99905_9818_1_11 e) ec99905_9818_1_82 ec99905_9818_1_77 (ec99905_9818_1_140 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)) (ec99905_9818_1_140 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e))

private theorem ec99905_9818_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9818_1_13) (Nat.mul (nat_lit 1048576) ec99905_9818_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_147 e ec99905_9818_1_13 ec99905_9818_1_54 (nat_lit 1048576) (ec99905_9818_1_165 e)

private theorem ec99905_9818_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13)) (Nat.mul (nat_lit 100) ec99905_9818_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_142 e ec99905_9818_1_13 ec99905_9818_1_53 (nat_lit 100) (ec99905_9818_1_137 e (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500)) (ec99905_9818_1_164 e))

private theorem ec99905_9818_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_69 ec99905_9818_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_166 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9818_1_42 e) (ec99905_9818_1_14 e) (ec99905_9818_1_7 e ec_h0) (ec99905_9818_1_43 e))

private theorem ec99905_9818_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add (nat_lit 0) ec99905_9818_1_54) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 (nat_lit 0) ec99905_9818_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9818_1_141 e)) (ec99905_9818_1_165 e)

private theorem ec99905_9818_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add (nat_lit 0) ec99905_9818_1_54) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_171 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_9818_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) ec99905_9818_1_32 ec99905_9818_1_62 → @Eq Real ec99905_9818_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) ec99905_9818_1_32 ec99905_9818_1_59 ec99905_9818_1_62 (ec99905_9818_1_169 e)

private theorem ec99905_9818_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_105) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_150 e ec99905_9818_1_105 Bool.false (nat_lit 989) (ec99905_9818_1_170 e ec_h0)

private theorem ec99905_9818_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 6487025909759)) ec99905_9818_1_58) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_58 Bool.true (nat_lit 6487025909759) (ec99905_9818_1_172 e)

private theorem ec99905_9818_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_116 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_107 ec99905_9818_1_116) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_107 ec99905_9818_1_116 Bool.false Bool.true (ec99905_9818_1_174 e ec_h0)

private theorem ec99905_9818_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_97 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_65 ec99905_9818_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_65 ec99905_9818_1_97 Bool.true Bool.false (ec99905_9818_1_175 e)

private theorem ec99905_9818_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_9818_1_36 (ec99905_9818_1_20 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_60 ec99905_9818_1_87) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_148 e ec99905_9818_1_36 (ec99905_9818_1_20 e) ec99905_9818_1_60 ec99905_9818_1_87 (ec99905_9818_1_137 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e)) (ec99905_9818_1_140 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e))

private theorem ec99905_9818_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_60 ec99905_9818_1_87) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_178 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9818_1_33 (ec99905_9818_1_12 e) (ec99905_9818_1_4 e ec_h0).1 ec99905_9818_1_34.1)

private theorem ec99905_9818_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9818_1_67 e) (ec99905_9818_1_68 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_74 ec99905_9818_1_80) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e (ec99905_9818_1_67 e) (ec99905_9818_1_68 e) ec99905_9818_1_74 ec99905_9818_1_80 (ec99905_9818_1_137 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e)) (ec99905_9818_1_140 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e))

private theorem ec99905_9818_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e))) (Nat.add ec99905_9818_1_76 ec99905_9818_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_9818_1_141 e) (ec99905_9818_1_44 e) (ec99905_9818_1_11 e) ec99905_9818_1_76 ec99905_9818_1_78 (ec99905_9818_1_137 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)) (ec99905_9818_1_137 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e))

private theorem ec99905_9818_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_150 e ec99905_9818_1_101 Bool.false (nat_lit 64880639999) (ec99905_9818_1_179 e ec_h0)

private theorem ec99905_9818_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (ec99905_9818_1_67 e) ec99905_9818_1_73 → @Eq Real (ec99905_9818_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) (ec99905_9818_1_67 e) ec99905_9818_1_102 ec99905_9818_1_73 (ec99905_9818_1_181 e)

private theorem ec99905_9818_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_79 ec99905_9818_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_146 e (ec99905_9818_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) ec99905_9818_1_79 ec99905_9818_1_106 (ec99905_9818_1_137 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e)) (ec99905_9818_1_167 e)

private theorem ec99905_9818_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_48 e) (ec99905_9818_1_37 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_71 ec99905_9818_1_66) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (ec99905_9818_1_37 e) (ec99905_9818_1_48 e) ec99905_9818_1_71 ec99905_9818_1_66 (ec99905_9818_1_137 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)) (ec99905_9818_1_140 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e))

private theorem ec99905_9818_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_71 ec99905_9818_1_66) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_185 e (ec99905_9818_1_41 e).2

private theorem ec99905_9818_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_99) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_99 Bool.false (nat_lit 989) (ec99905_9818_1_186 e)

private theorem ec99905_9818_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_100 ec99905_9818_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_100 ec99905_9818_1_120 Bool.false Bool.false (ec99905_9818_1_187 e)

private theorem ec99905_9818_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) (Nat.add ec99905_9818_1_70 ec99905_9818_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_145 e (ec99905_9818_1_37 e) ec99905_9818_1_19 ec99905_9818_1_70 ec99905_9818_1_56 (ec99905_9818_1_140 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)) (ec99905_9818_1_168 e)

private theorem ec99905_9818_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9818_1_36 ec99905_9818_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_63 ec99905_9818_1_57) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e ec99905_9818_1_32 ec99905_9818_1_36 ec99905_9818_1_63 ec99905_9818_1_57 (ec99905_9818_1_137 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e)) (ec99905_9818_1_140 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e))

private theorem ec99905_9818_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_63 ec99905_9818_1_57) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_190 e ec99905_9818_1_34.2

private theorem ec99905_9818_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_95) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_95 Bool.false (nat_lit 64880639999) (ec99905_9818_1_191 e)

private theorem ec99905_9818_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9818_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_173 e (ec99905_9818_1_140 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e))

private theorem ec99905_9818_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_193 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9818_1_32 ec99905_9818_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec99905_9818_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_183 e (ec99905_9818_1_140 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e))

private theorem ec99905_9818_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_94 Bool.false (nat_lit 64880639999) (ec99905_9818_1_194 e)

private theorem ec99905_9818_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_111 ec99905_9818_1_104) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_111 ec99905_9818_1_104 Bool.false Bool.false (ec99905_9818_1_146 e (ec99905_9818_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9818_1_18 e)) ec99905_9818_1_81 ec99905_9818_1_92 (ec99905_9818_1_137 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)) (ec99905_9818_1_147 e (ec99905_9818_1_18 e) ec99905_9818_1_88 (nat_lit 10) (ec99905_9818_1_153 e)) (ec99905_9818_1_17 e ec99905_9818_1_8 ((by decide +kernel))).2.2.1) (ec99905_9818_1_182 e ec_h0)

private theorem ec99905_9818_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_195 e ((ec99905_9818_1_55 e).2.2.2.2.2.2.1 (ec99905_9818_1_115 e ec_h0))

private theorem ec99905_9818_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_96 ec99905_9818_1_113) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_96 ec99905_9818_1_113 Bool.false Bool.false (ec99905_9818_1_196 e)

private theorem ec99905_9818_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_117 ec99905_9818_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_117 ec99905_9818_1_119 Bool.false Bool.false (ec99905_9818_1_198 e ec_h0)

private theorem ec99905_9818_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9818_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_86 ec99905_9818_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9818_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) ec99905_9818_1_86 ec99905_9818_1_98 (ec99905_9818_1_142 e (ec99905_9818_1_45 e) ec99905_9818_1_83 (nat_lit 65536) (ec99905_9818_1_137 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e))) (ec99905_9818_1_189 e)

private theorem ec99905_9818_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_86 ec99905_9818_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_201 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_9818_1_37 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9818_1_12 e) ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec99905_9818_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_114) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_114 Bool.true (nat_lit 989) (ec99905_9818_1_202 e)

private theorem ec99905_9818_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_96 ec99905_9818_1_113) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_199 e (ec99905_9818_1_150 e ec99905_9818_1_112 Bool.false (nat_lit 64880639) (ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9818_1_20 e)) (ec99905_9818_1_45 e) ec99905_9818_1_89 ec99905_9818_1_84 (ec99905_9818_1_142 e (ec99905_9818_1_20 e) ec99905_9818_1_85 (nat_lit 1000) (ec99905_9818_1_137 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e))) (ec99905_9818_1_140 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9818_1_12 e) ec99905_9818_1_9 ((by decide +kernel))).2.2.1))

private theorem ec99905_9818_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_108 ec99905_9818_1_123) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_108 ec99905_9818_1_123 Bool.false Bool.false (ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9818_1_18 e)) (ec99905_9818_1_44 e) ec99905_9818_1_91 ec99905_9818_1_75 (ec99905_9818_1_142 e (ec99905_9818_1_18 e) ec99905_9818_1_90 (nat_lit 1000) (ec99905_9818_1_137 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e))) (ec99905_9818_1_140 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)) (ec99905_9818_1_28 e).2.1) (ec99905_9818_1_197 e ec_h0)

private theorem ec99905_9818_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_65 ec99905_9818_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_177 e (ec99905_9818_1_192 e)

private theorem ec99905_9818_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_129 ec99905_9818_1_136) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_129 ec99905_9818_1_136 Bool.false Bool.true (ec99905_9818_1_205 e ec_h0)

private theorem ec99905_9818_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_107 ec99905_9818_1_116) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_176 e ec_h0 (ec99905_9818_1_203 e)

private theorem ec99905_9818_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_128 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_124 ec99905_9818_1_128) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_124 ec99905_9818_1_128 Bool.true Bool.false (ec99905_9818_1_208 e ec_h0)

private theorem ec99905_9818_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_100 ec99905_9818_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_188 e (ec99905_9818_1_204 e)

private theorem ec99905_9818_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) → @LT.lt Real Real.instLT (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_9818_1_64 e) (ec99905_9818_1_61 e) h

private theorem ec99905_9818_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (Nat.add ec99905_9818_1_134 ec99905_9818_1_151) (ec99905_9818_1_143 e ec99905_9818_1_134 ec99905_9818_1_151 Bool.true Bool.true (ec99905_9818_1_143 e ec99905_9818_1_122 ec99905_9818_1_127 Bool.true Bool.false (ec99905_9818_1_143 e ec99905_9818_1_103 ec99905_9818_1_110 Bool.true Bool.true (ec99905_9818_1_180 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) (ec99905_9818_1_211 e h) (ec99905_9818_1_115 e ec_h0))) (ec99905_9818_1_206 e)) (ec99905_9818_1_210 e)) (ec99905_9818_1_207 e ec_h0 (ec99905_9818_1_209 e ec_h0 (ec99905_9818_1_200 e ec_h0 (ec99905_9818_1_184 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9818_1_40 e) (ec99905_9818_1_2 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) ((ec99905_9818_1_55 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9818_1_14 e) ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_2 e) (ec99905_9818_1_27 e ec_h0))) (ec99905_9818_1_211 e h)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_le_goodPrec : e.quota ≤ e.goodPrec := by
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) (ec99905_9818_1_212 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

lemma charge_floor (hw : w.Valid) : e.quota ≤ w.H := e.quota_le_goodPrec.trans hw.H_ge

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

/-- Markov thinning. -/
private lemma thin {P : Emb qbar → Prop} {δ c M : ℝ}
    {k : Emb qbar → ℝ}
    (lk : light k) (mk : c * δ ≤ mean qbar k) (nk : ∀ v, 0 ≤ k v)
    (hk : ∀ v, 0 < k v → k v = c ∧ P v)
    {d : Emb qbar → ℝ} (ld : light d) (nd : ∀ v, 0 ≤ d v)
    (md : mean qbar d ≤ M * δ / 2) (hc : 0 ≤ c) (hm : 0 < M) :
    ∃ j : Emb qbar → ℝ, light j ∧ c * δ / 2 ≤ mean qbar j ∧ (∀ v, 0 ≤ j v) ∧
      ∀ v, 0 < j v → d v ≤ M ∧ j v = c ∧ P v := by
  let j := {v | d v ≤ M}.indicator k
  have lj : light j := lk.indicator _
  have nj (v) : 0 ≤ j v := Set.indicator_nonneg (fun v _ => nk v) _
  refine ⟨j, lj, ?_, nj, ?_⟩
  · have aux (v) : M * (k v - j v) ≤ c * d v := by
      by_cases h : d v ≤ M
      · simpa [j,h] using mul_nonneg hc (nd v)
      · have hk' : k v ≤ c :=
          (le_or_gt (k v) 0).elim (fun h => h.trans hc) (fun h => (hk v h).1.le)
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (show _ ≤ c by linarith [nj v]) hm.le |>.trans
          (mul_le_mul_of_nonneg_right (not_le.mp h).le hc)
    have := mean_mono ((lk.sub lj).const_mul M) (ld.const_mul c) aux
    rw [mean_const_mul, mean_sub, mean_const_mul] at this
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_left md hc, mul_le_mul_of_nonneg_left mk hm.le]
  · intro v hv
    by_cases h : d v ≤ M
    · have e : j v = k v := by simp [j,h]
      rw [e] at hv ⊢
      exact ⟨h, hk v hv⟩
    · simp [j,h] at hv

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

variable [Big e]

lemma apt_weights (hw : w.Valid) (hz : z.Valid) :
    ∃ d : Emb qbar → ℝ, light d ∧ mean qbar d ≤ 3 ∧ (∀ v, v.arch 1 ≤ d v) ∧
      ∀ v, Apt w z v.cHom (d v) := by
  obtain ⟨h,lh,nh,mh,hh⟩ := hw.height
  obtain ⟨k,lk,nk,mk,hk⟩ := hz
  have hpos : 0 < w.H := e.quota_pos.trans_le (charge_floor hw)
  have epos := e.ell_pos
  let d (v : Emb qbar) := v.arch 1 + w.H⁻¹ * h v + e.ℓ⁻¹ * k v
  have bounds (v) : v.arch 1 ≤ d v ∧ h v ≤ w.H * d v ∧ k v ≤ e.ℓ * d v := by
    have hp := mul_nonneg (inv_nonneg.mpr hpos.le) (nh v)
    have kp := mul_nonneg (inv_nonneg.mpr epos.le) (nk v)
    have ap := v.arch_nonneg zero_le_one
    rw [← inv_mul_le_iff₀ hpos, ← inv_mul_le_iff₀ epos]
    unfold d
    constructor
    · linarith only [hp, kp]
    constructor <;> linarith only [ap, hp, kp]
  refine ⟨d, ((light_arch _).add (lh.const_mul _)).add (lk.const_mul _), ?_,
    fun v => (bounds v).1, ?_⟩
  · have bh : w.H⁻¹ * mean qbar h ≤ 1 := by rwa [inv_mul_le_iff₀ hpos, mul_one]
    have bk : e.ℓ⁻¹ * mean qbar k ≤ 1 := by rwa [inv_mul_le_iff₀ epos, mul_one]
    unfold d
    rw [mean_add, mean_add, mean_arch, mean_const_mul, mean_const_mul]
    linarith only [bh, bk]
  · intro v x hx
    obtain ⟨_,bh,bk⟩ := bounds v
    have hb := Real.one_le_exp ((nk v).trans bk)
    exact {
      eta i := VecSmall.mono (hk v (fun i => x (.sample i)) (fun _ => hx _) i) bk
      ctl := ⟨fun v i j => (hx (.speed v i j)).trans hb, fun i j => (hx (.pen i j)).trans hb⟩
      move p a := (hh v (fun i => x (.move i)) (fun _ => hx _) p a).mono bh
    }

private theorem ec23643_5585_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_239 (ec23643_5585_1_481 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_239 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) ec23643_5585_1_204 ec23643_5585_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_5585_1_204) (Nat.mul n ec23643_5585_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_488 e ec23643_5585_1_204 ec23643_5585_1_254

private theorem ec23643_5585_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_233 (ec23643_5585_1_479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_233 ec23643_5585_1_22 (ec23643_5585_1_479 e) (ec23643_5585_1_484 e)

private theorem ec23643_5585_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_223 (ec23643_5585_1_476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_223 ec23643_5585_1_23 (ec23643_5585_1_476 e) (ec23643_5585_1_506 e)

private theorem ec23643_5585_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_215 (ec23643_5585_1_474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_215 ec23643_5585_1_20 (ec23643_5585_1_474 e) (ec23643_5585_1_507 e)

private theorem ec23643_5585_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_206 (ec23643_5585_1_471 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_206 (ec23643_5585_1_228 e) (ec23643_5585_1_471 e) (ec23643_5585_1_508 e)

private theorem ec23643_5585_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_195 (ec23643_5585_1_467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_195 (ec23643_5585_1_208 e) (ec23643_5585_1_467 e) (ec23643_5585_1_510 e)

private theorem ec23643_5585_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_187 (ec23643_5585_1_462 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_187 (ec23643_5585_1_259 e) (ec23643_5585_1_462 e) (ec23643_5585_1_511 e)

private theorem ec23643_5585_1_513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_182 (ec23643_5585_1_452 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_182 (ec23643_5585_1_360 e) (ec23643_5585_1_452 e) (ec23643_5585_1_512 e)

private theorem ec23643_5585_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_172 (ec23643_5585_1_437 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_172 (ec23643_5585_1_118 e) (ec23643_5585_1_437 e) (ec23643_5585_1_513 e)

private theorem ec23643_5585_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_135 (ec23643_5585_1_427 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_135 (ec23643_5585_1_72 e) (ec23643_5585_1_427 e) (ec23643_5585_1_514 e)

private theorem ec23643_5585_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_104 ec23643_5585_1_390 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_104 (ec23643_5585_1_220 e) ec23643_5585_1_390 (ec23643_5585_1_515 e)

private theorem ec23643_5585_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_67 ec23643_5585_1_357 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_67 ec23643_5585_1_197 ec23643_5585_1_357 (ec23643_5585_1_517 e)

private theorem ec23643_5585_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_32 ec23643_5585_1_272 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_32 ec23643_5585_1_209 ec23643_5585_1_272 (ec23643_5585_1_518 e)

private theorem ec23643_5585_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) ec23643_5585_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 ec23643_5585_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_482 e ec23643_5585_1_19 ec23643_5585_1_204 ec23643_5585_1_127 (ec23643_5585_1_521 e)

private theorem ec23643_5585_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) (Nat.mul (nat_lit 406) ec23643_5585_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_499 e (nat_lit 406) (ec23643_5585_1_528 e)

private theorem ec23643_5585_1_546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_5585_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_339 ec23643_5585_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_490 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_5585_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) ec23643_5585_1_339 ec23643_5585_1_264 (ec23643_5585_1_492 e ec23643_5585_1_22 ec23643_5585_1_335 (nat_lit 256) (ec23643_5585_1_487 e ec23643_5585_1_233 ec23643_5585_1_22 (ec23643_5585_1_479 e) (ec23643_5585_1_484 e))) (ec23643_5585_1_537 e)

private theorem ec23643_5585_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_339 ec23643_5585_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_546 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit [Big e] in
lemma tick_nonneg (e : Layout) : 0 ≤ e.tick := Real.exp_nonneg _

private theorem ec23643_7481_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec23643_7481_1_40 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec23643_7481_1_73 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec23643_7481_1_49 e)

private theorem ec23643_7481_1_80 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_7481_1_72 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_7481_1_72 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec23643_7481_1_72

private theorem ec23643_7481_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_73 e ec23643_7481_1_26 ((by decide +kernel))

private theorem ec23643_7481_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_145 e).2

private theorem ec23643_7481_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_73 e ec23643_7481_1_36 ((by decide +kernel))).2

private theorem ec23643_7481_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_73 e ec23643_7481_1_25 ((by decide +kernel))).2

private theorem ec23643_7481_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_150 e).2.1

private theorem ec23643_7481_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_151 e).2.1

private theorem ec23643_7481_1_182 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_7481_1_177)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_7481_1_177)) ec23643_7481_1_177) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec23643_7481_1_177

private theorem ec23643_7481_1_184 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_7481_1_177) :=
  ec23643_7481_1_182.1

private theorem ec23643_7481_1_185 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_7481_1_177)) ec23643_7481_1_177 :=
  ec23643_7481_1_182.2

private theorem ec23643_7481_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_213 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_213 e))) (ec23643_7481_1_213 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec23643_7481_1_213 e)

private theorem ec23643_7481_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_213 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_220 e).1

private theorem ec23643_7481_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_235 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_235 e))) (ec23643_7481_1_235 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec23643_7481_1_235 e)

private theorem ec23643_7481_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_237 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_237 e))) (ec23643_7481_1_237 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec23643_7481_1_237 e)

private theorem ec23643_7481_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec23643_7481_1_213 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec23643_7481_1_213 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_7481_1_213 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_40 (nat_lit 2) (ec23643_7481_1_213 e)

private theorem ec23643_7481_1_258 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_7481_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_7481_1_50)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec23643_7481_1_177 ec23643_7481_1_50 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec23643_7481_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_206 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_206 e) ec23643_7481_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_206 e) ec23643_7481_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_206 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_206 e) → @LE.le Real Real.instLE (ec23643_7481_1_206 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_206 e) ec23643_7481_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec23643_7481_1_206 e) ec23643_7481_1_25 ((by decide +kernel))).2

private theorem ec23643_7481_1_281 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 ec23643_7481_1_32 ec23643_7481_1_268 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268

private theorem ec23643_7481_1_282 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268

private theorem ec23643_7481_1_283 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268

private theorem ec23643_7481_1_285 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_7481_1_280

private theorem ec23643_7481_1_287 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_7481_1_280

private theorem ec23643_7481_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_274 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_274 e) ec23643_7481_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_274 e) ec23643_7481_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_274 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_274 e) → @LE.le Real Real.instLE (ec23643_7481_1_274 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_274 e) ec23643_7481_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec23643_7481_1_274 e) ec23643_7481_1_31 ((by decide +kernel))).2

private theorem ec23643_7481_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_49 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_183 (ec23643_7481_1_49 e) ec23643_7481_1_184 (ec23643_7481_1_18 e ec_h0)

private theorem ec23643_7481_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_183) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec23643_7481_1_183 (ec23643_7481_1_49 e) (ec23643_7481_1_18 e ec_h0) ec23643_7481_1_184

private theorem ec23643_7481_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec23643_7481_1_50 (ec23643_7481_1_299 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_50 (ec23643_7481_1_299 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec23643_7481_1_50 (ec23643_7481_1_299 e)

private theorem ec23643_7481_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) ec23643_7481_1_65 (ec23643_7481_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_7481_1_353 e)

private theorem ec23643_7481_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_7481_1_151 e).1 (ec23643_7481_1_308 e ec_h0)

private theorem ec23643_7481_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_219 e) ec23643_7481_1_197) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_219 e) ec23643_7481_1_197 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_7481_1_171 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

private theorem ec23643_7481_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LT.lt Real Real.instLT (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_239 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_239 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)

private theorem ec23643_7481_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)

private theorem ec23643_7481_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)

private theorem ec23643_7481_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) ec23643_7481_1_33 (ec23643_7481_1_388 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)

private theorem ec23643_7481_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_27 (ec23643_7481_1_400 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_97 (ec23643_7481_1_397 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LT.lt Real Real.instLT (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LE.le Real Real.instLE (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LE.le Real Real.instLE (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LE.le Real Real.instLE (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_338 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_348 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_338 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_348 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)

private theorem ec23643_7481_1_456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 ec23643_7481_1_16 ec23643_7481_1_117 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 ec23643_7481_1_16 ec23643_7481_1_188 ec23643_7481_1_117 ec23643_7481_1_281

private theorem ec23643_7481_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec23643_7481_1_299 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec23643_7481_1_208 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec23643_7481_1_299 e) (ec23643_7481_1_208 e) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_208 e) ec23643_7481_1_176 Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))

private theorem ec23643_7481_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_398 e) ec23643_7481_1_198) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_398 e) ec23643_7481_1_198 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_7481_1_179 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec23643_7481_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LT.lt Real Real.instLT (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LE.le Real Real.instLE (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LE.le Real Real.instLE (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LE.le Real Real.instLE (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_447 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_447 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)

private theorem ec23643_7481_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) ec23643_7481_1_54 (ec23643_7481_1_463 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_474 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_474 e)

private theorem ec23643_7481_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_474 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_474 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_474 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_474 e)

private theorem ec23643_7481_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) ec23643_7481_1_38 (ec23643_7481_1_218 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_357 e ec23643_7481_1_38 (ec23643_7481_1_227 e) (ec23643_7481_1_218 e) (ec23643_7481_1_359 e)

private theorem ec23643_7481_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_138 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_139 (ec23643_7481_1_508 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_138 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_139 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_138 (ec23643_7481_1_506 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_139 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)

private theorem ec23643_7481_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)

private theorem ec23643_7481_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) ec23643_7481_1_29 (ec23643_7481_1_548 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)

private theorem ec23643_7481_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) ec23643_7481_1_6 (ec23643_7481_1_248 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) ec23643_7481_1_6 (ec23643_7481_1_299 e) (ec23643_7481_1_248 e) (ec23643_7481_1_407 e)

private theorem ec23643_7481_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) ec23643_7481_1_4 ec23643_7481_1_111 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_357 e ec23643_7481_1_4 (ec23643_7481_1_70 e) ec23643_7481_1_111 (ec23643_7481_1_502 e)

private theorem ec23643_7481_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_12 (ec23643_7481_1_256 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e)

private theorem ec23643_7481_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_64 ec23643_7481_1_316 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_429 e ec23643_7481_1_64 (ec23643_7481_1_227 e) ec23643_7481_1_316 (ec23643_7481_1_427 e)

private theorem ec23643_7481_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) ec23643_7481_1_29 (ec23643_7481_1_378 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_469 e ec23643_7481_1_29 (ec23643_7481_1_299 e) (ec23643_7481_1_378 e) (ec23643_7481_1_473 e)

private theorem ec23643_7481_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_39 ec23643_7481_1_221 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_429 e ec23643_7481_1_39 ec23643_7481_1_188 ec23643_7481_1_221 (ec23643_7481_1_564 e)

private theorem ec23643_7481_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_2 ec23643_7481_1_106 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_429 e ec23643_7481_1_2 ec23643_7481_1_78 ec23643_7481_1_106 (ec23643_7481_1_577 e)

private theorem ec23643_7481_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_132 (ec23643_7481_1_486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_132 (ec23643_7481_1_223 e) (ec23643_7481_1_486 e) (ec23643_7481_1_528 e)

private theorem ec23643_7481_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_127 (ec23643_7481_1_487 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_127 (ec23643_7481_1_231 e) (ec23643_7481_1_487 e) (ec23643_7481_1_532 e)

private theorem ec23643_7481_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) ec23643_7481_1_15 (ec23643_7481_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_469 e ec23643_7481_1_15 ec23643_7481_1_50 (ec23643_7481_1_361 e) (ec23643_7481_1_576 e)

private theorem ec23643_7481_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) ec23643_7481_1_15 (ec23643_7481_1_409 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) ec23643_7481_1_15 (ec23643_7481_1_448 e) (ec23643_7481_1_409 e) (ec23643_7481_1_554 e)

private theorem ec23643_7481_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_97 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_426 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_7481_1_583 e)

private theorem ec23643_7481_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_108 (ec23643_7481_1_446 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_108 (ec23643_7481_1_223 e) (ec23643_7481_1_446 e) (ec23643_7481_1_587 e)

private theorem ec23643_7481_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_103 (ec23643_7481_1_451 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_103 ec23643_7481_1_177 (ec23643_7481_1_451 e) (ec23643_7481_1_586 e)

private theorem ec23643_7481_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_89 (ec23643_7481_1_390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_89 ec23643_7481_1_177 (ec23643_7481_1_390 e) (ec23643_7481_1_600 e)

private theorem ec23643_7481_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_88 (ec23643_7481_1_392 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_88 (ec23643_7481_1_227 e) (ec23643_7481_1_392 e) (ec23643_7481_1_601 e)

private theorem ec23643_7481_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_56 (ec23643_7481_1_315 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_56 ec23643_7481_1_199 (ec23643_7481_1_315 e) (ec23643_7481_1_608 e)

private theorem ec23643_7481_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_57 (ec23643_7481_1_317 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_57 ec23643_7481_1_199 (ec23643_7481_1_317 e) (ec23643_7481_1_609 e)

private theorem ec23643_7481_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_306 (ec23643_7481_1_621 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_34 ec23643_7481_1_272 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_34 (ec23643_7481_1_70 e) ec23643_7481_1_272 (ec23643_7481_1_616 e)

private theorem ec23643_7481_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) (ec23643_7481_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_138 ec23643_7481_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_524 e ec23643_7481_1_34 (ec23643_7481_1_70 e) ec23643_7481_1_272 (ec23643_7481_1_616 e)

private theorem ec23643_7481_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) (ec23643_7481_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_139 ec23643_7481_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_533 e ec23643_7481_1_28 (ec23643_7481_1_70 e) ec23643_7481_1_270 (ec23643_7481_1_617 e)

private theorem ec23643_7481_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_28 ec23643_7481_1_270 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_28 (ec23643_7481_1_70 e) ec23643_7481_1_270 (ec23643_7481_1_617 e)

private theorem ec23643_7481_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_50 ec23643_7481_1_319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_7481_1_50) (Nat.mul n ec23643_7481_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e ec23643_7481_1_50 ec23643_7481_1_319

private theorem ec23643_7481_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_7 ec23643_7481_1_115 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_7 ec23643_7481_1_188 ec23643_7481_1_115 (ec23643_7481_1_637 e)

private theorem ec23643_7481_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_20 ec23643_7481_1_109 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_20 ec23643_7481_1_188 ec23643_7481_1_109 (ec23643_7481_1_640 e)

private theorem ec23643_7481_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_138 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_524 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145600)) (ec23643_7481_1_643 e)

private theorem ec23643_7481_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_139 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_533 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 166000)) (ec23643_7481_1_644 e)

private theorem ec23643_7481_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_384 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (Nat.add ec23643_7481_1_85 ec23643_7481_1_170) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_320 e) (nat_lit 0) (ec23643_7481_1_45 ec23643_7481_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_7481_1_417 e)) (ec23643_7481_1_421 e ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_417 e) ec23643_7481_1_85 ec23643_7481_1_170 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_7481_1_417 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_219 e) (nat_lit 0) ec23643_7481_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_417 e)) (ec23643_7481_1_420 e (nat_lit 1) (ec23643_7481_1_219 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23643_7481_1_563 e)) (ec23643_7481_1_222 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_417 e) (ec23643_7481_1_219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_320 e)) ec23643_7481_1_51 ec23643_7481_1_102 (ec23643_7481_1_421 e (nat_lit 1) (ec23643_7481_1_219 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23643_7481_1_563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_7481_1_417 e) (ec23643_7481_1_320 e) ec23643_7481_1_86 (nat_lit 4) (ec23643_7481_1_420 e ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec23643_7481_1_320 e) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 3) (ec23643_7481_1_374 e))))) (ec23643_7481_1_245 e).1

private theorem ec23643_7481_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_298 (ec23643_7481_1_620 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_298 ec23643_7481_1_21 (ec23643_7481_1_620 e) (ec23643_7481_1_622 e)

private theorem ec23643_7481_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_348 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (Nat.add ec23643_7481_1_135 ec23643_7481_1_302) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_348 e) (nat_lit 0) (ec23643_7481_1_71 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_7481_1_474 e)) (ec23643_7481_1_471 e (nat_lit 1) (ec23643_7481_1_348 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_589 e)) (nat_lit 0) ((by decide +kernel)) (ec23643_7481_1_476 e ec23643_7481_1_135 ec23643_7481_1_302 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_7481_1_474 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_116 (ec23643_7481_1_475 e) (ec23643_7481_1_470 e ec23643_7481_1_15 ec23643_7481_1_50 (ec23643_7481_1_361 e) (ec23643_7481_1_576 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec23643_7481_1_476 e ec23643_7481_1_136 ec23643_7481_1_267 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_7481_1_474 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_299 e) (nat_lit 0) ec23643_7481_1_128 (ec23643_7481_1_475 e) (ec23643_7481_1_470 e ec23643_7481_1_29 (ec23643_7481_1_299 e) (ec23643_7481_1_378 e) (ec23643_7481_1_473 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) (Nat.add ec23643_7481_1_122 ec23643_7481_1_169) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_299 e) (nat_lit 0) (ec23643_7481_1_47 ec23643_7481_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_7481_1_403 e)) (ec23643_7481_1_404 e ec23643_7481_1_6 (ec23643_7481_1_299 e) (ec23643_7481_1_248 e) (ec23643_7481_1_407 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_403 e) ec23643_7481_1_122 ec23643_7481_1_169 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_7481_1_403 e) ec23643_7481_1_92 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_7481_1_403 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_208 e) (nat_lit 0) ec23643_7481_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_403 e)) (ec23643_7481_1_405 e (nat_lit 1) (ec23643_7481_1_208 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23643_7481_1_561 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec23643_7481_1_49 e) ec23643_7481_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_403 e) (ec23643_7481_1_225 e) (ec23643_7481_1_299 e) ec23643_7481_1_95 ec23643_7481_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_7481_1_403 e) (ec23643_7481_1_208 e) ec23643_7481_1_52 (nat_lit 3) (ec23643_7481_1_404 e (nat_lit 1) (ec23643_7481_1_208 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23643_7481_1_561 e))) (ec23643_7481_1_405 e ec23643_7481_1_6 (ec23643_7481_1_299 e) (ec23643_7481_1_248 e) (ec23643_7481_1_407 e)) (ec23643_7481_1_457 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_474 e) (ec23643_7481_1_335 e) (ec23643_7481_1_348 e) ec23643_7481_1_229 ec23643_7481_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23643_7481_1_474 e) ec23643_7481_1_50 (ec23643_7481_1_299 e) ec23643_7481_1_107 ec23643_7481_1_123 (ec23643_7481_1_471 e ec23643_7481_1_15 ec23643_7481_1_50 (ec23643_7481_1_361 e) (ec23643_7481_1_576 e)) (ec23643_7481_1_471 e ec23643_7481_1_29 (ec23643_7481_1_299 e) (ec23643_7481_1_378 e) (ec23643_7481_1_473 e))) (ec23643_7481_1_470 e (nat_lit 1) (ec23643_7481_1_348 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_589 e)) (ec23643_7481_1_336 e))))

private theorem ec23643_7481_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_472 e).1 (ec23643_7481_1_246 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) (Nat.add ec23643_7481_1_83 ec23643_7481_1_181) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_448 e) (nat_lit 0) (ec23643_7481_1_42 ec23643_7481_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_7481_1_551 e)) (ec23643_7481_1_553 e ec23643_7481_1_15 (ec23643_7481_1_448 e) (ec23643_7481_1_409 e) (ec23643_7481_1_554 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_551 e) ec23643_7481_1_83 ec23643_7481_1_181 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_7481_1_551 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_398 e) (nat_lit 0) ec23643_7481_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_551 e)) (ec23643_7481_1_552 e (nat_lit 1) (ec23643_7481_1_398 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_590 e)) (ec23643_7481_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_551 e) (ec23643_7481_1_398 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_7481_1_448 e)) ec23643_7481_1_59 ec23643_7481_1_118 (ec23643_7481_1_553 e (nat_lit 1) (ec23643_7481_1_398 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_7481_1_551 e) (ec23643_7481_1_448 e) ec23643_7481_1_91 (nat_lit 2) (ec23643_7481_1_552 e ec23643_7481_1_15 (ec23643_7481_1_448 e) (ec23643_7481_1_409 e) (ec23643_7481_1_554 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec23643_7481_1_448 e) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 1) (ec23643_7481_1_468 e)))))

private theorem ec23643_7481_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_290) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_290 (ec23643_7481_1_213 e) (ec23643_7481_1_619 e) (ec23643_7481_1_649 e)

private theorem ec23643_7481_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_290 (ec23643_7481_1_619 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_290 (ec23643_7481_1_213 e) (ec23643_7481_1_619 e) (ec23643_7481_1_649 e)

private theorem ec23643_7481_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_236 e) ec23643_7481_1_422 → @Eq Real (ec23643_7481_1_236 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_438 ec23643_7481_1_422) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (ec23643_7481_1_213 e) (ec23643_7481_1_236 e) ec23643_7481_1_438 ec23643_7481_1_422 (ec23643_7481_1_626 e ec23643_7481_1_290 (ec23643_7481_1_213 e) (ec23643_7481_1_619 e) (ec23643_7481_1_649 e))

private theorem ec23643_7481_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_7481_1_261 (ec23643_7481_1_227 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (Nat.add ec23643_7481_1_318 ec23643_7481_1_303) ec23643_7481_1_261 (ec23643_7481_1_227 e) (Nat.add ec23643_7481_1_133 ec23643_7481_1_157) (ec23643_7481_1_100 ec23643_7481_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_7481_1_424 e) ec23643_7481_1_78 ec23643_7481_1_217 ec23643_7481_1_133 ec23643_7481_1_157 (ec23643_7481_1_426 e ec23643_7481_1_2 ec23643_7481_1_78 ec23643_7481_1_106 (ec23643_7481_1_577 e)) (ec23643_7481_1_433 e ec23643_7481_1_188 ec23643_7481_1_142 (nat_lit 64) (ec23643_7481_1_426 e ec23643_7481_1_39 ec23643_7481_1_188 ec23643_7481_1_221 (ec23643_7481_1_564 e)))) (ec23643_7481_1_428 e ec23643_7481_1_64 (ec23643_7481_1_227 e) ec23643_7481_1_316 (ec23643_7481_1_427 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_7481_1_431 e ec23643_7481_1_318 ec23643_7481_1_303 Bool.true Bool.true (ec23643_7481_1_431 e ec23643_7481_1_162 ec23643_7481_1_264 Bool.false Bool.true (ec23643_7481_1_432 e ec23643_7481_1_140 Bool.false (nat_lit 9) (ec23643_7481_1_434 e ec23643_7481_1_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_124 (nat_lit 0) (ec23643_7481_1_428 e ec23643_7481_1_2 ec23643_7481_1_78 ec23643_7481_1_106 (ec23643_7481_1_577 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_7481_1_424 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec23643_7481_1_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec23643_7481_1_432 e ec23643_7481_1_257 Bool.true (nat_lit 63) (ec23643_7481_1_435 e ec23643_7481_1_203 ec23643_7481_1_74 ec23643_7481_1_152 ec23643_7481_1_134 (ec23643_7481_1_436 e ec23643_7481_1_188 ec23643_7481_1_141 (nat_lit 10) (ec23643_7481_1_428 e ec23643_7481_1_39 ec23643_7481_1_188 ec23643_7481_1_221 (ec23643_7481_1_564 e))) (ec23643_7481_1_433 e ec23643_7481_1_50 ec23643_7481_1_119 (nat_lit 7) (ec23643_7481_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 (Nat.add ec23643_7481_1_104 ec23643_7481_1_87) ec23643_7481_1_203 ec23643_7481_1_74 (Nat.mul (nat_lit 10) ec23643_7481_1_93) (Nat.mul (nat_lit 7) ec23643_7481_1_63) (ec23643_7481_1_287 ec23643_7481_1_188 ec23643_7481_1_93 (nat_lit 10) (ec23643_7481_1_282 ec23643_7481_1_16 ec23643_7481_1_188 ec23643_7481_1_117 ec23643_7481_1_281)) (ec23643_7481_1_285 ec23643_7481_1_50 ec23643_7481_1_63 (nat_lit 7) (ec23643_7481_1_283 (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_7481_1_456)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_7481_1_280 ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_104 ec23643_7481_1_87 (ec23643_7481_1_285 ec23643_7481_1_188 ec23643_7481_1_96 (nat_lit 100) (ec23643_7481_1_283 ec23643_7481_1_16 ec23643_7481_1_188 ec23643_7481_1_117 ec23643_7481_1_281)) (ec23643_7481_1_287 ec23643_7481_1_50 ec23643_7481_1_61 (nat_lit 70) (ec23643_7481_1_282 (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_7481_1_456)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec23643_7481_1_431 e ec23643_7481_1_265 ec23643_7481_1_144 Bool.false Bool.true (ec23643_7481_1_432 e ec23643_7481_1_259 Bool.false (nat_lit 9) (ec23643_7481_1_434 e ec23643_7481_1_69 (ec23643_7481_1_227 e) ec23643_7481_1_131 ec23643_7481_1_154 (ec23643_7481_1_436 e ec23643_7481_1_50 ec23643_7481_1_105 (nat_lit 200) (ec23643_7481_1_428 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_7481_1_583 e))) (ec23643_7481_1_426 e ec23643_7481_1_64 (ec23643_7481_1_227 e) ec23643_7481_1_316 (ec23643_7481_1_427 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (Nat.add ec23643_7481_1_234 ec23643_7481_1_238) ec23643_7481_1_69 (ec23643_7481_1_227 e) (Nat.mul (nat_lit 200) ec23643_7481_1_84) (ec23643_7481_1_68 ec23643_7481_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_7481_1_353 e) ec23643_7481_1_50 ec23643_7481_1_84 (nat_lit 200) (ec23643_7481_1_358 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_7481_1_562 e))) (ec23643_7481_1_355 e ec23643_7481_1_38 (ec23643_7481_1_227 e) (ec23643_7481_1_218 e) (ec23643_7481_1_359 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_7481_1_353 e) ec23643_7481_1_234 ec23643_7481_1_238 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_7481_1_353 e) ec23643_7481_1_205 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_7481_1_353 e) ec23643_7481_1_72 (ec23643_7481_1_70 e) ec23643_7481_1_114 ec23643_7481_1_113 (ec23643_7481_1_360 e ec23643_7481_1_50 ec23643_7481_1_90 (nat_lit 100) (ec23643_7481_1_355 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_7481_1_562 e))) (ec23643_7481_1_358 e ec23643_7481_1_4 (ec23643_7481_1_70 e) ec23643_7481_1_111 (ec23643_7481_1_502 e)) (ec23643_7481_1_80 ec23643_7481_1_199 (ec23643_7481_1_70 e) (ec23643_7481_1_80 ec23643_7481_1_177 ec23643_7481_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23643_7481_1_177 ec23643_7481_1_72 ec23643_7481_1_258) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23643_7481_1_199 ec23643_7481_1_177 ec23643_7481_1_185)) (ec23643_7481_1_309 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_7481_1_353 e) (ec23643_7481_1_99 e) (ec23643_7481_1_227 e) ec23643_7481_1_130 ec23643_7481_1_126 (ec23643_7481_1_360 e (ec23643_7481_1_70 e) ec23643_7481_1_110 (nat_lit 2) (ec23643_7481_1_355 e ec23643_7481_1_4 (ec23643_7481_1_70 e) ec23643_7481_1_111 (ec23643_7481_1_502 e))) (ec23643_7481_1_358 e ec23643_7481_1_38 (ec23643_7481_1_227 e) (ec23643_7481_1_218 e) (ec23643_7481_1_359 e)) (ec23643_7481_1_160 e)))))) (ec23643_7481_1_432 e ec23643_7481_1_125 Bool.true (nat_lit 1551) (ec23643_7481_1_435 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_424 e)) (ec23643_7481_1_591 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec23643_7481_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_208 e) ec23643_7481_1_75 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_208 e) ec23643_7481_1_75) (ec23643_7481_1_227 e) ec23643_7481_1_261 (ec23643_7481_1_40 (nat_lit 64) (ec23643_7481_1_208 e) ec23643_7481_1_50 ((ec23643_7481_1_150 e).1 (ec23643_7481_1_308 e ec_h0))) (ec23643_7481_1_655 e ec_h0)

private theorem ec23643_7481_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_7481_1_75 (ec23643_7481_1_208 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23643_7481_1_208 e) ec23643_7481_1_75 (ec23643_7481_1_656 e ec_h0)

private theorem ec23643_7481_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_286 ec23643_7481_1_22 (ec23643_7481_1_618 e) (ec23643_7481_1_653 e)

private theorem ec23643_7481_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_286 ec23643_7481_1_22 (ec23643_7481_1_618 e) (ec23643_7481_1_653 e)

private theorem ec23643_7481_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_286 (ec23643_7481_1_618 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_286 ec23643_7481_1_22 (ec23643_7481_1_618 e) (ec23643_7481_1_653 e)

private theorem ec23643_7481_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_294 ec23643_7481_1_352) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_546 e ec23643_7481_1_294 ec23643_7481_1_352 Bool.false Bool.true (ec23643_7481_1_545 e ec23643_7481_1_284 Bool.false (nat_lit 399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_7481_1_527 e) ec23643_7481_1_199 (ec23643_7481_1_70 e) ec23643_7481_1_210 ec23643_7481_1_194 (ec23643_7481_1_531 e ec23643_7481_1_57 ec23643_7481_1_199 (ec23643_7481_1_317 e) (ec23643_7481_1_609 e)) (ec23643_7481_1_639 e) (ec23643_7481_1_309 e ec_h0))) (ec23643_7481_1_546 e ec23643_7481_1_196 ec23643_7481_1_276 Bool.true Bool.true (ec23643_7481_1_545 e ec23643_7481_1_172 Bool.true (nat_lit 39929) (ec23643_7481_1_541 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_527 e)) (ec23643_7481_1_646 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec23643_7481_1_541 e ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_186 ec23643_7481_1_168 (ec23643_7481_1_535 e ec23643_7481_1_188 ec23643_7481_1_166 (nat_lit 100) (ec23643_7481_1_531 e ec23643_7481_1_20 ec23643_7481_1_188 ec23643_7481_1_109 (ec23643_7481_1_640 e))) (ec23643_7481_1_534 e ec23643_7481_1_50 ec23643_7481_1_153 (nat_lit 70) (ec23643_7481_1_646 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))

private theorem ec23643_7481_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) ec23643_7481_1_550 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_445 ec23643_7481_1_550) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_546 e ec23643_7481_1_445 ec23643_7481_1_550 Bool.true Bool.false (ec23643_7481_1_661 e ec_h0)

private theorem ec23643_7481_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_442 ec23643_7481_1_443) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_546 e ec23643_7481_1_442 ec23643_7481_1_443 Bool.false Bool.false (ec23643_7481_1_546 e ec23643_7481_1_325 ec23643_7481_1_300 Bool.false Bool.false (ec23643_7481_1_545 e ec23643_7481_1_305 Bool.false (nat_lit 399) (ec23643_7481_1_542 e ec23643_7481_1_177 ec23643_7481_1_199 ec23643_7481_1_240 ec23643_7481_1_209 (ec23643_7481_1_531 e ec23643_7481_1_103 ec23643_7481_1_177 (ec23643_7481_1_451 e) (ec23643_7481_1_586 e)) (ec23643_7481_1_533 e ec23643_7481_1_57 ec23643_7481_1_199 (ec23643_7481_1_317 e) (ec23643_7481_1_609 e)) ec23643_7481_1_185)) (ec23643_7481_1_545 e ec23643_7481_1_291 Bool.false (nat_lit 399) (ec23643_7481_1_542 e ec23643_7481_1_72 ec23643_7481_1_177 ec23643_7481_1_164 ec23643_7481_1_242 (ec23643_7481_1_535 e ec23643_7481_1_50 ec23643_7481_1_156 (nat_lit 100) (ec23643_7481_1_531 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 166000)) (ec23643_7481_1_644 e))) (ec23643_7481_1_533 e ec23643_7481_1_103 ec23643_7481_1_177 (ec23643_7481_1_451 e) (ec23643_7481_1_586 e)) ec23643_7481_1_258))) (ec23643_7481_1_546 e ec23643_7481_1_311 ec23643_7481_1_337 Bool.false Bool.false (ec23643_7481_1_545 e ec23643_7481_1_295 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_7481_1_527 e) (ec23643_7481_1_227 e) (ec23643_7481_1_99 e) ec23643_7481_1_230 ec23643_7481_1_207 (ec23643_7481_1_531 e ec23643_7481_1_88 (ec23643_7481_1_227 e) (ec23643_7481_1_392 e) (ec23643_7481_1_601 e)) (ec23643_7481_1_534 e (ec23643_7481_1_70 e) ec23643_7481_1_194 (nat_lit 2) (ec23643_7481_1_639 e)) (ec23643_7481_1_160 e))) (ec23643_7481_1_545 e ec23643_7481_1_321 Bool.false (nat_lit 49) (ec23643_7481_1_542 e (ec23643_7481_1_101 e) (ec23643_7481_1_223 e) ec23643_7481_1_216 ec23643_7481_1_250 (ec23643_7481_1_535 e (ec23643_7481_1_70 e) ec23643_7481_1_192 (nat_lit 10) (ec23643_7481_1_531 e ec23643_7481_1_28 (ec23643_7481_1_70 e) ec23643_7481_1_270 (ec23643_7481_1_617 e))) (ec23643_7481_1_533 e ec23643_7481_1_132 (ec23643_7481_1_223 e) (ec23643_7481_1_486 e) (ec23643_7481_1_528 e)) (ec23643_7481_1_161 e))))

private theorem ec23643_7481_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e))) (Nat.mul (nat_lit 4) ec23643_7481_1_383) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (Nat.add (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec23643_7481_1_383) ec23643_7481_1_437)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) ec23643_7481_1_437 (Nat.mul (nat_lit 4) ec23643_7481_1_383) (ec23643_7481_1_652 e)

private theorem ec23643_7481_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_279) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_279 (ec23643_7481_1_236 e) (ec23643_7481_1_615 e) (ec23643_7481_1_660 e)

private theorem ec23643_7481_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_279 (ec23643_7481_1_615 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_279 (ec23643_7481_1_236 e) (ec23643_7481_1_615 e) (ec23643_7481_1_660 e)

private theorem ec23643_7481_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_236 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_279) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_279 (ec23643_7481_1_236 e) (ec23643_7481_1_615 e) (ec23643_7481_1_660 e)

private theorem ec23643_7481_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add ec23643_7481_1_370 ec23643_7481_1_419) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_536 e ec23643_7481_1_370 ec23643_7481_1_419 Bool.true Bool.true (ec23643_7481_1_536 e ec23643_7481_1_293 ec23643_7481_1_200 Bool.false Bool.true (ec23643_7481_1_544 e ec23643_7481_1_289 Bool.false (nat_lit 349) (ec23643_7481_1_539 e ec23643_7481_1_199 (ec23643_7481_1_70 e) ec23643_7481_1_212 ec23643_7481_1_191 (ec23643_7481_1_529 e ec23643_7481_1_56 ec23643_7481_1_199 (ec23643_7481_1_315 e) (ec23643_7481_1_608 e)) (ec23643_7481_1_638 e) (ec23643_7481_1_309 e ec_h0))) (ec23643_7481_1_544 e ec23643_7481_1_173 Bool.true (nat_lit 34929) (ec23643_7481_1_543 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_526 e)) (ec23643_7481_1_645 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec23643_7481_1_536 e ec23643_7481_1_277 ec23643_7481_1_310 Bool.true Bool.false (ec23643_7481_1_543 e ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_195 ec23643_7481_1_165 (ec23643_7481_1_540 e ec23643_7481_1_188 ec23643_7481_1_167 (nat_lit 100) (ec23643_7481_1_529 e ec23643_7481_1_7 ec23643_7481_1_188 ec23643_7481_1_115 (ec23643_7481_1_637 e))) (ec23643_7481_1_537 e ec23643_7481_1_50 ec23643_7481_1_155 (nat_lit 70) (ec23643_7481_1_645 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec23643_7481_1_544 e ec23643_7481_1_297 Bool.false (nat_lit 349) (ec23643_7481_1_538 e ec23643_7481_1_177 ec23643_7481_1_199 ec23643_7481_1_224 ec23643_7481_1_202 (ec23643_7481_1_529 e ec23643_7481_1_89 ec23643_7481_1_177 (ec23643_7481_1_390 e) (ec23643_7481_1_600 e)) (ec23643_7481_1_524 e ec23643_7481_1_56 ec23643_7481_1_199 (ec23643_7481_1_315 e) (ec23643_7481_1_608 e)) ec23643_7481_1_185)))

private theorem ec23643_7481_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) ec23643_7481_1_558 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add ec23643_7481_1_492 ec23643_7481_1_558) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_536 e ec23643_7481_1_492 ec23643_7481_1_558 Bool.true Bool.false (ec23643_7481_1_668 e ec_h0)

private theorem ec23643_7481_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_22) ec23643_7481_1_430 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22)) (Nat.add ec23643_7481_1_423 ec23643_7481_1_430) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_236 e) ec23643_7481_1_22 ec23643_7481_1_423 ec23643_7481_1_430 (ec23643_7481_1_667 e)

private theorem ec23643_7481_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_275 (ec23643_7481_1_614 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_275 (ec23643_7481_1_235 e) (ec23643_7481_1_614 e) (ec23643_7481_1_666 e)

private theorem ec23643_7481_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_275) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_275 (ec23643_7481_1_235 e) (ec23643_7481_1_614 e) (ec23643_7481_1_666 e)

private theorem ec23643_7481_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_275) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_275 (ec23643_7481_1_235 e) (ec23643_7481_1_614 e) (ec23643_7481_1_666 e)

private theorem ec23643_7481_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_255 e) ec23643_7481_1_399 → @Eq Real (ec23643_7481_1_255 e) (ec23643_7481_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_413 ec23643_7481_1_399) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (ec23643_7481_1_235 e) (ec23643_7481_1_255 e) ec23643_7481_1_413 ec23643_7481_1_399 (ec23643_7481_1_672 e)

private theorem ec23643_7481_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_439 ec23643_7481_1_425) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_21) ec23643_7481_1_22 ec23643_7481_1_439 ec23643_7481_1_425 (ec23643_7481_1_627 e ec23643_7481_1_21 ec23643_7481_1_439 (ec23643_7481_1_625 e ec23643_7481_1_298 ec23643_7481_1_21 (ec23643_7481_1_620 e) (ec23643_7481_1_622 e))) (ec23643_7481_1_658 e)

private theorem ec23643_7481_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_439 ec23643_7481_1_425) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_675 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4))

private theorem ec23643_7481_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_208 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_273 (ec23643_7481_1_208 e) (ec23643_7481_1_613 e) (ec23643_7481_1_671 e)

private theorem ec23643_7481_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_273 (ec23643_7481_1_208 e) (ec23643_7481_1_613 e) (ec23643_7481_1_671 e)

private theorem ec23643_7481_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_273 (ec23643_7481_1_613 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_273 (ec23643_7481_1_208 e) (ec23643_7481_1_613 e) (ec23643_7481_1_671 e)

private theorem ec23643_7481_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_519) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_519 Bool.false (nat_lit 1638399) (ec23643_7481_1_676 e)

private theorem ec23643_7481_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e))) ec23643_7481_1_412 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_627 e (ec23643_7481_1_208 e) ec23643_7481_1_412 (ec23643_7481_1_677 e)

private theorem ec23643_7481_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_208 e))) (Nat.mul (nat_lit 4) ec23643_7481_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_208 e) ec23643_7481_1_411 (nat_lit 4) (ec23643_7481_1_678 e)

private theorem ec23643_7481_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec23643_7481_1_208 e)) (Nat.mul (nat_lit 3) ec23643_7481_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e (ec23643_7481_1_208 e) ec23643_7481_1_412 (nat_lit 3) (ec23643_7481_1_677 e)

private theorem ec23643_7481_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_271 (ec23643_7481_1_612 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_271 ec23643_7481_1_23 (ec23643_7481_1_612 e) (ec23643_7481_1_679 e)

private theorem ec23643_7481_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_271 ec23643_7481_1_23 (ec23643_7481_1_612 e) (ec23643_7481_1_679 e)

private theorem ec23643_7481_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_271 ec23643_7481_1_23 (ec23643_7481_1_612 e) (ec23643_7481_1_679 e)

private theorem ec23643_7481_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_235 e) ec23643_7481_1_415 → @Eq Real (ec23643_7481_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_412 ec23643_7481_1_415) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) (ec23643_7481_1_235 e) ec23643_7481_1_412 ec23643_7481_1_415 (ec23643_7481_1_681 e)

private theorem ec23643_7481_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_213 e) ec23643_7481_1_437 → @LT.lt Real Real.instLT (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_416 ec23643_7481_1_437) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) ec23643_7481_1_416 ec23643_7481_1_437 (ec23643_7481_1_682 e)

private theorem ec23643_7481_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_236 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_438 ec23643_7481_1_422) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_654 e (ec23643_7481_1_665 e)

private theorem ec23643_7481_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_438 ec23643_7481_1_422) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_689 e (ec23643_7481_1_220 e).2

private theorem ec23643_7481_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23)) ec23643_7481_1_406 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_627 e ec23643_7481_1_23 ec23643_7481_1_406 (ec23643_7481_1_685 e)

private theorem ec23643_7481_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_23) (Nat.mul (nat_lit 2) ec23643_7481_1_406) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e ec23643_7481_1_23 ec23643_7481_1_406 (nat_lit 2) (ec23643_7481_1_685 e)

private theorem ec23643_7481_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_188 ec23643_7481_1_330 → @Eq Real ec23643_7481_1_23 ec23643_7481_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_408 ec23643_7481_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e ec23643_7481_1_23 ec23643_7481_1_188 ec23643_7481_1_408 ec23643_7481_1_330 (ec23643_7481_1_686 e)

private theorem ec23643_7481_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_445 ec23643_7481_1_550) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_662 e ec_h0 (ec23643_7481_1_663 e)

private theorem ec23643_7481_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_266 (ec23643_7481_1_255 e) (ec23643_7481_1_607 e) (ec23643_7481_1_684 e)

private theorem ec23643_7481_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_266 (ec23643_7481_1_255 e) (ec23643_7481_1_607 e) (ec23643_7481_1_684 e)

private theorem ec23643_7481_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_266 (ec23643_7481_1_607 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_266 (ec23643_7481_1_255 e) (ec23643_7481_1_607 e) (ec23643_7481_1_684 e)

private theorem ec23643_7481_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_514) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_514 Bool.false (nat_lit 1638399) (ec23643_7481_1_690 e)

private theorem ec23643_7481_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_24 ec23643_7481_1_373 → @Eq Real ec23643_7481_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_406 ec23643_7481_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) ec23643_7481_1_24 ec23643_7481_1_406 ec23643_7481_1_373 (ec23643_7481_1_691 e)

private theorem ec23643_7481_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22)) (Nat.add ec23643_7481_1_423 ec23643_7481_1_430) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_670 e (ec23643_7481_1_659 e)

private theorem ec23643_7481_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_574 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_518 ec23643_7481_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_518 ec23643_7481_1_574 Bool.false Bool.false (ec23643_7481_1_698 e)

private theorem ec23643_7481_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_262 (ec23643_7481_1_606 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_262 (ec23643_7481_1_326 e) (ec23643_7481_1_606 e) (ec23643_7481_1_697 e)

private theorem ec23643_7481_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_326 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_262) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_262 (ec23643_7481_1_326 e) (ec23643_7481_1_606 e) (ec23643_7481_1_697 e)

private theorem ec23643_7481_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_326 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_262) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_262 (ec23643_7481_1_326 e) (ec23643_7481_1_606 e) (ec23643_7481_1_697 e)

private theorem ec23643_7481_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_326 e) ec23643_7481_1_393 → @Eq Real (ec23643_7481_1_326 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_509 ec23643_7481_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22) (ec23643_7481_1_326 e) ec23643_7481_1_509 ec23643_7481_1_393 (ec23643_7481_1_700 e)

private theorem ec23643_7481_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_255 e)) ec23643_7481_1_401 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e))) (Nat.add ec23643_7481_1_394 ec23643_7481_1_401) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_326 e) (ec23643_7481_1_255 e) ec23643_7481_1_394 ec23643_7481_1_401 (ec23643_7481_1_703 e)

private theorem ec23643_7481_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_7481_1_296 e) (ec23643_7481_1_223 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (Nat.add ec23643_7481_1_445 ec23643_7481_1_550) (ec23643_7481_1_296 e) (ec23643_7481_1_223 e) (Nat.add ec23643_7481_1_232 ec23643_7481_1_189) (ec23643_7481_1_146 ec23643_7481_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_7481_1_527 e) (ec23643_7481_1_227 e) ec23643_7481_1_214 ec23643_7481_1_232 ec23643_7481_1_189 (ec23643_7481_1_533 e ec23643_7481_1_88 (ec23643_7481_1_227 e) (ec23643_7481_1_392 e) (ec23643_7481_1_601 e)) (ec23643_7481_1_534 e ec23643_7481_1_188 ec23643_7481_1_178 (nat_lit 2) (ec23643_7481_1_533 e ec23643_7481_1_20 ec23643_7481_1_188 ec23643_7481_1_109 (ec23643_7481_1_640 e)))) (ec23643_7481_1_531 e ec23643_7481_1_132 (ec23643_7481_1_223 e) (ec23643_7481_1_486 e) (ec23643_7481_1_528 e)) (nat_lit 49) ((by decide +kernel)) (ec23643_7481_1_694 e ec_h0)

private theorem ec23643_7481_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_213 e) (ec23643_7481_1_228 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_213 e) (ec23643_7481_1_228 e)) (ec23643_7481_1_223 e) (ec23643_7481_1_296 e) (ec23643_7481_1_249 e (ec23643_7481_1_208 e) (ec23643_7481_1_364 e ec_h0)) (ec23643_7481_1_707 e ec_h0)

private theorem ec23643_7481_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23643_7481_1_213 e) (ec23643_7481_1_228 e) (ec23643_7481_1_708 e ec_h0)

private theorem ec23643_7481_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_260) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_260 (ec23643_7481_1_231 e) (ec23643_7481_1_605 e) (ec23643_7481_1_702 e)

private theorem ec23643_7481_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_260 (ec23643_7481_1_605 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_260 (ec23643_7481_1_231 e) (ec23643_7481_1_605 e) (ec23643_7481_1_702 e)

private theorem ec23643_7481_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_260) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_260 (ec23643_7481_1_231 e) (ec23643_7481_1_605 e) (ec23643_7481_1_702 e)

private theorem ec23643_7481_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_440 ec23643_7481_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e ec23643_7481_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_23) ec23643_7481_1_440 ec23643_7481_1_410 (ec23643_7481_1_626 e ec23643_7481_1_298 ec23643_7481_1_21 (ec23643_7481_1_620 e) (ec23643_7481_1_622 e)) (ec23643_7481_1_692 e)

private theorem ec23643_7481_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_440 ec23643_7481_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_713 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec23643_7481_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_416 ec23643_7481_1_437) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_688 e (ec23643_7481_1_652 e)

private theorem ec23643_7481_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) (Nat.mul (nat_lit 10) ec23643_7481_1_391) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e (ec23643_7481_1_231 e) ec23643_7481_1_391 (nat_lit 10) (ec23643_7481_1_712 e)

private theorem ec23643_7481_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e))) (Nat.mul (nat_lit 65536) ec23643_7481_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_231 e) ec23643_7481_1_389 (nat_lit 65536) (ec23643_7481_1_710 e)

private theorem ec23643_7481_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_511) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_511 Bool.false (nat_lit 1638399) (ec23643_7481_1_714 e)

private theorem ec23643_7481_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_206 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_254 (ec23643_7481_1_206 e) (ec23643_7481_1_604 e) (ec23643_7481_1_711 e)

private theorem ec23643_7481_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_254 (ec23643_7481_1_604 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_254 (ec23643_7481_1_206 e) (ec23643_7481_1_604 e) (ec23643_7481_1_711 e)

private theorem ec23643_7481_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_254 (ec23643_7481_1_206 e) (ec23643_7481_1_604 e) (ec23643_7481_1_711 e)

private theorem ec23643_7481_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) ec23643_7481_1_466 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_396 ec23643_7481_1_466) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) ec23643_7481_1_396 ec23643_7481_1_466 (ec23643_7481_1_717 e)

private theorem ec23643_7481_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_582 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_515 ec23643_7481_1_582) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_515 ec23643_7481_1_582 Bool.false Bool.false (ec23643_7481_1_718 e)

private theorem ec23643_7481_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e))) ec23643_7481_1_385 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_627 e (ec23643_7481_1_206 e) ec23643_7481_1_385 (ec23643_7481_1_719 e)

private theorem ec23643_7481_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e))) (Nat.mul (nat_lit 4) ec23643_7481_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_206 e) ec23643_7481_1_383 (nat_lit 4) (ec23643_7481_1_721 e)

private theorem ec23643_7481_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_66 ec23643_7481_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_385 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e (ec23643_7481_1_206 e) ec23643_7481_1_66 ec23643_7481_1_385 ec23643_7481_1_329 (ec23643_7481_1_719 e)

private theorem ec23643_7481_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_299 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_243) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_243 (ec23643_7481_1_299 e) (ec23643_7481_1_602 e) (ec23643_7481_1_720 e)

private theorem ec23643_7481_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_243 (ec23643_7481_1_602 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_243 (ec23643_7481_1_299 e) (ec23643_7481_1_602 e) (ec23643_7481_1_720 e)

private theorem ec23643_7481_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_299 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_243) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_243 (ec23643_7481_1_299 e) (ec23643_7481_1_602 e) (ec23643_7481_1_720 e)

private theorem ec23643_7481_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_237 e) ec23643_7481_1_368 → @Eq Real (ec23643_7481_1_237 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_385 ec23643_7481_1_368) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) (ec23643_7481_1_237 e) ec23643_7481_1_385 ec23643_7481_1_368 (ec23643_7481_1_724 e)

private theorem ec23643_7481_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_225 e) ec23643_7481_1_414 → @Eq Real (ec23643_7481_1_299 e) (ec23643_7481_1_225 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_380 ec23643_7481_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_299 e) (ec23643_7481_1_225 e) ec23643_7481_1_380 ec23643_7481_1_414 (ec23643_7481_1_729 e)

private theorem ec23643_7481_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_226 (ec23643_7481_1_599 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_226 (ec23643_7481_1_278 e) (ec23643_7481_1_599 e) (ec23643_7481_1_728 e)

private theorem ec23643_7481_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_226) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_226 (ec23643_7481_1_278 e) (ec23643_7481_1_599 e) (ec23643_7481_1_728 e)

private theorem ec23643_7481_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_226) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_226 (ec23643_7481_1_278 e) (ec23643_7481_1_599 e) (ec23643_7481_1_728 e)

private theorem ec23643_7481_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) (Nat.mul (nat_lit 100) ec23643_7481_1_377) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e (ec23643_7481_1_278 e) ec23643_7481_1_377 (nat_lit 100) (ec23643_7481_1_734 e)

private theorem ec23643_7481_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_412 ec23643_7481_1_415) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_687 e (ec23643_7481_1_673 e)

private theorem ec23643_7481_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_412 ec23643_7481_1_415) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_736 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_7481_1_208 e))

private theorem ec23643_7481_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) ec23643_7481_1_395 → @Eq Real (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_376 ec23643_7481_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) ec23643_7481_1_376 ec23643_7481_1_395 (ec23643_7481_1_733 e)

private theorem ec23643_7481_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_211 (ec23643_7481_1_598 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_504) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_504 Bool.false (nat_lit 1638399) (ec23643_7481_1_737 e)

private theorem ec23643_7481_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_193 (ec23643_7481_1_596 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_402 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_521 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_505 ec23643_7481_1_521) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_505 ec23643_7481_1_521 Bool.false Bool.false (ec23643_7481_1_742 e)

private theorem ec23643_7481_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_255 e) (ec23643_7481_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_413 ec23643_7481_1_399) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_674 e (ec23643_7481_1_696 e)

private theorem ec23643_7481_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_413 ec23643_7481_1_399) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_747 e (ec23643_7481_1_245 e).2

private theorem ec23643_7481_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_24) ec23643_7481_1_375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24)) (Nat.add ec23643_7481_1_371 ec23643_7481_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_402 e) ec23643_7481_1_24 ec23643_7481_1_371 ec23643_7481_1_375 (ec23643_7481_1_744 e)

private theorem ec23643_7481_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_237 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_180 (ec23643_7481_1_237 e) (ec23643_7481_1_595 e) (ec23643_7481_1_743 e)

private theorem ec23643_7481_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_237 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_180 (ec23643_7481_1_237 e) (ec23643_7481_1_595 e) (ec23643_7481_1_743 e)

private theorem ec23643_7481_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_180 (ec23643_7481_1_595 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_180 (ec23643_7481_1_237 e) (ec23643_7481_1_595 e) (ec23643_7481_1_743 e)

private theorem ec23643_7481_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_500) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_500 Bool.false (nat_lit 1638399) (ec23643_7481_1_748 e)

private theorem ec23643_7481_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_252 e) ec23643_7481_1_343 → @Eq Real (ec23643_7481_1_252 e) (ec23643_7481_1_237 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_369 ec23643_7481_1_343) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (ec23643_7481_1_237 e) (ec23643_7481_1_252 e) ec23643_7481_1_369 ec23643_7481_1_343 (ec23643_7481_1_750 e)

private theorem ec23643_7481_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_159 (ec23643_7481_1_592 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_159 (ec23643_7481_1_351 e) (ec23643_7481_1_592 e) (ec23643_7481_1_752 e)

private theorem ec23643_7481_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_351 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_159 (ec23643_7481_1_351 e) (ec23643_7481_1_592 e) (ec23643_7481_1_752 e)

private theorem ec23643_7481_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_159 (ec23643_7481_1_351 e) (ec23643_7481_1_592 e) (ec23643_7481_1_752 e)

private theorem ec23643_7481_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_503 ec23643_7481_1_481) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_503 ec23643_7481_1_481 Bool.false Bool.false (ec23643_7481_1_753 e)

private theorem ec23643_7481_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (Nat.add (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec23643_7481_1_383) ec23643_7481_1_437)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_664 e (ec23643_7481_1_725 e)

private theorem ec23643_7481_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (Nat.add (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Nat.mul (Nat.succ (nat_lit 415849)) (Nat.add (Nat.mul (nat_lit 4) ec23643_7481_1_383) ec23643_7481_1_437)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_759 e (nat_lit 415849)

private theorem ec23643_7481_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_760 e ((by decide +kernel))

private theorem ec23643_7481_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) Bool.true → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_761 e Bool.true

private theorem ec23643_7481_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e))) (Nat.mul (nat_lit 65536) ec23643_7481_1_366) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_351 e) ec23643_7481_1_366 (nat_lit 65536) (ec23643_7481_1_757 e)

private theorem ec23643_7481_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_137 (ec23643_7481_1_584 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_137 (ec23643_7481_1_344 e) (ec23643_7481_1_584 e) (ec23643_7481_1_755 e)

private theorem ec23643_7481_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_344 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_137) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_137 (ec23643_7481_1_344 e) (ec23643_7481_1_584 e) (ec23643_7481_1_755 e)

private theorem ec23643_7481_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_137) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_137 (ec23643_7481_1_344 e) (ec23643_7481_1_584 e) (ec23643_7481_1_755 e)

private theorem ec23643_7481_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) ec23643_7481_1_452 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_367 ec23643_7481_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) ec23643_7481_1_367 ec23643_7481_1_452 (ec23643_7481_1_763 e)

private theorem ec23643_7481_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) ec23643_7481_1_382 → @Eq Real (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_363 ec23643_7481_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) ec23643_7481_1_363 ec23643_7481_1_382 (ec23643_7481_1_765 e)

private theorem ec23643_7481_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_351 e) ec23643_7481_1_365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) (Nat.add ec23643_7481_1_362 ec23643_7481_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e (ec23643_7481_1_344 e) (ec23643_7481_1_351 e) ec23643_7481_1_362 ec23643_7481_1_365 (ec23643_7481_1_766 e)

private theorem ec23643_7481_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_460 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_129 (ec23643_7481_1_460 e) (ec23643_7481_1_578 e) (ec23643_7481_1_764 e)

private theorem ec23643_7481_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_129 (ec23643_7481_1_578 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_129 (ec23643_7481_1_460 e) (ec23643_7481_1_578 e) (ec23643_7481_1_764 e)

private theorem ec23643_7481_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_129 (ec23643_7481_1_460 e) (ec23643_7481_1_578 e) (ec23643_7481_1_764 e)

private theorem ec23643_7481_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_348 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_112 (ec23643_7481_1_348 e) (ec23643_7481_1_572 e) (ec23643_7481_1_771 e)

private theorem ec23643_7481_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_348 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_112 (ec23643_7481_1_348 e) (ec23643_7481_1_572 e) (ec23643_7481_1_771 e)

private theorem ec23643_7481_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_112 (ec23643_7481_1_572 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_112 (ec23643_7481_1_348 e) (ec23643_7481_1_572 e) (ec23643_7481_1_771 e)

private theorem ec23643_7481_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) ec23643_7481_1_465 → @Eq Real (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_356 ec23643_7481_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) ec23643_7481_1_356 ec23643_7481_1_465 (ec23643_7481_1_770 e)

private theorem ec23643_7481_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e))) (Nat.add ec23643_7481_1_394 ec23643_7481_1_401) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_706 e (ec23643_7481_1_695 e)

private theorem ec23643_7481_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_66 ec23643_7481_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_350 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e (ec23643_7481_1_348 e) ec23643_7481_1_66 ec23643_7481_1_350 ec23643_7481_1_329 (ec23643_7481_1_774 e)

private theorem ec23643_7481_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_335 e) ec23643_7481_1_462 → @Eq Real (ec23643_7481_1_348 e) (ec23643_7481_1_335 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_349 ec23643_7481_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_348 e) (ec23643_7481_1_335 e) ec23643_7481_1_349 ec23643_7481_1_462 (ec23643_7481_1_773 e)

private theorem ec23643_7481_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_450 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_82 (ec23643_7481_1_450 e) (ec23643_7481_1_557 e) (ec23643_7481_1_775 e)

private theorem ec23643_7481_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_82 (ec23643_7481_1_450 e) (ec23643_7481_1_557 e) (ec23643_7481_1_775 e)

private theorem ec23643_7481_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_82 (ec23643_7481_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_82 (ec23643_7481_1_450 e) (ec23643_7481_1_557 e) (ec23643_7481_1_775 e)

private theorem ec23643_7481_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_326 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_509 ec23643_7481_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_705 e (ec23643_7481_1_704 e)

private theorem ec23643_7481_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_509 ec23643_7481_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_783 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_7481_1_320 e) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 4) (ec23643_7481_1_374 e) ((by decide +kernel))).1 (ec23643_7481_1_222 e))

private theorem ec23643_7481_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_402 e) ec23643_7481_1_372 → @Eq Real (ec23643_7481_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_495 ec23643_7481_1_372) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e)) (ec23643_7481_1_402 e) ec23643_7481_1_495 ec23643_7481_1_372 (ec23643_7481_1_777 e)

private theorem ec23643_7481_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_60 (ec23643_7481_1_513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_60 (ec23643_7481_1_252 e) (ec23643_7481_1_513 e) (ec23643_7481_1_782 e)

private theorem ec23643_7481_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_60 (ec23643_7481_1_252 e) (ec23643_7481_1_513 e) (ec23643_7481_1_782 e)

private theorem ec23643_7481_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_60 (ec23643_7481_1_252 e) (ec23643_7481_1_513 e) (ec23643_7481_1_782 e)

private theorem ec23643_7481_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_565) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_565 Bool.false (nat_lit 1638399) (ec23643_7481_1_784 e)

private theorem ec23643_7481_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_299 e) (ec23643_7481_1_225 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_380 ec23643_7481_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_731 e (ec23643_7481_1_683 e)

private theorem ec23643_7481_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_380 ec23643_7481_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_790 e (ec23643_7481_1_457 e)

private theorem ec23643_7481_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_485 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_30 (ec23643_7481_1_485 e) ec23643_7481_1_269 (ec23643_7481_1_786 e)

private theorem ec23643_7481_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_30 ec23643_7481_1_269 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_30 (ec23643_7481_1_485 e) ec23643_7481_1_269 (ec23643_7481_1_786 e)

private theorem ec23643_7481_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_30 (ec23643_7481_1_485 e) ec23643_7481_1_269 (ec23643_7481_1_786 e)

private theorem ec23643_7481_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_450 e)) ec23643_7481_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e))) (Nat.add ec23643_7481_1_345 ec23643_7481_1_347) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_252 e) (ec23643_7481_1_450 e) ec23643_7481_1_345 ec23643_7481_1_347 (ec23643_7481_1_787 e)

private theorem ec23643_7481_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_560 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_566 ec23643_7481_1_560) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_566 ec23643_7481_1_560 Bool.false Bool.false (ec23643_7481_1_789 e)

private theorem ec23643_7481_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24)) ec23643_7481_1_496) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_496 Bool.false (nat_lit 24) (ec23643_7481_1_791 e)

private theorem ec23643_7481_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_3 ec23643_7481_1_120 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_3 ec23643_7481_1_188 ec23643_7481_1_120 (ec23643_7481_1_793 e)

private theorem ec23643_7481_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_3 ec23643_7481_1_188 ec23643_7481_1_120 (ec23643_7481_1_793 e)

private theorem ec23643_7481_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_3 ec23643_7481_1_188 ec23643_7481_1_120 (ec23643_7481_1_793 e)

private theorem ec23643_7481_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_416 ec23643_7481_1_437) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_715 e (ec23643_7481_1_709 e ec_h0)

private theorem ec23643_7481_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_460 e) ec23643_7481_1_354 → @LT.lt Real Real.instLT (ec23643_7481_1_485 e) (ec23643_7481_1_460 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_339 ec23643_7481_1_354) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (ec23643_7481_1_485 e) (ec23643_7481_1_460 e) ec23643_7481_1_339 ec23643_7481_1_354 (ec23643_7481_1_792 e)

private theorem ec23643_7481_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 239934955492332774293504200)) (ec23643_7481_1_798 e)

private theorem ec23643_7481_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 239934955492332774293504200)) (ec23643_7481_1_798 e)

private theorem ec23643_7481_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_7481_1_188)) (Nat.mul (nat_lit 100) ec23643_7481_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e ec23643_7481_1_188 ec23643_7481_1_327 (nat_lit 100) (ec23643_7481_1_799 e)

private theorem ec23643_7481_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_567 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_498 ec23643_7481_1_567) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_498 ec23643_7481_1_567 Bool.false Bool.false (ec23643_7481_1_797 e)

private theorem ec23643_7481_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1222549)) ec23643_7481_1_510) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_635 e ec23643_7481_1_510 Bool.true (nat_lit 1222549) (ec23643_7481_1_801 e ec_h0)

private theorem ec23643_7481_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_7481_1_50) (Nat.mul (nat_lit 70) ec23643_7481_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_642 e (nat_lit 70) (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_7481_1_50)) (Nat.mul (nat_lit 18446744073709551616) ec23643_7481_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e ec23643_7481_1_50 ec23643_7481_1_323 (nat_lit 18446744073709551616) (ec23643_7481_1_803 e)

private theorem ec23643_7481_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_7481_1_50) (Nat.mul (nat_lit 1048576) ec23643_7481_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_642 e (nat_lit 1048576) (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_299 e) ec23643_7481_1_379 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_50 (ec23643_7481_1_299 e)) (Nat.add ec23643_7481_1_319 ec23643_7481_1_379) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e ec23643_7481_1_50 (ec23643_7481_1_299 e) ec23643_7481_1_319 ec23643_7481_1_379 (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_67 ec23643_7481_1_331 → @LT.lt Real Real.instLT ec23643_7481_1_215 ec23643_7481_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_340 ec23643_7481_1_331) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_340 ec23643_7481_1_331 (ec23643_7481_1_805 e)

private theorem ec23643_7481_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_505 ec23643_7481_1_521) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_746 e (ec23643_7481_1_680 e)

private theorem ec23643_7481_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add (nat_lit 0) ec23643_7481_1_319) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_7481_1_623 e)) (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add (nat_lit 0) ec23643_7481_1_319) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_814 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec23643_7481_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_208 e) ec23643_7481_1_412 → @LT.lt Real Real.instLT ec23643_7481_1_75 (ec23643_7481_1_208 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_328 ec23643_7481_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e ec23643_7481_1_75 (ec23643_7481_1_208 e) ec23643_7481_1_328 ec23643_7481_1_412 (ec23643_7481_1_809 e)

private theorem ec23643_7481_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_406 ec23643_7481_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_699 e (ec23643_7481_1_740 e)

private theorem ec23643_7481_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_406 ec23643_7481_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_817 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2))

private theorem ec23643_7481_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 59983738873083165484482534)) ec23643_7481_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_332 Bool.true (nat_lit 59983738873083165484482534) (ec23643_7481_1_815 e)

private theorem ec23643_7481_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_491) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_491 Bool.false (nat_lit 1638399) (ec23643_7481_1_818 e)

private theorem ec23643_7481_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_449 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_342 ec23643_7481_1_449) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_342 ec23643_7481_1_449 Bool.true Bool.true (ec23643_7481_1_819 e)

private theorem ec23643_7481_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_493 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_494 ec23643_7481_1_493) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_494 ec23643_7481_1_493 Bool.false Bool.false (ec23643_7481_1_820 e)

private theorem ec23643_7481_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_376 ec23643_7481_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_738 e (ec23643_7481_1_716 e)

private theorem ec23643_7481_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_376 ec23643_7481_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_823 e (ec23643_7481_1_263 e).2.1

private theorem ec23643_7481_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 163839999)) ec23643_7481_1_490) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_490 Bool.false (nat_lit 163839999) (ec23643_7481_1_824 e)

private theorem ec23643_7481_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_237 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_385 ec23643_7481_1_368) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_730 e (ec23643_7481_1_751 e)

private theorem ec23643_7481_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_385 ec23643_7481_1_368) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_826 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_7481_1_206 e))

private theorem ec23643_7481_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_488 Bool.false (nat_lit 1638399) (ec23643_7481_1_827 e)

private theorem ec23643_7481_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_23 ec23643_7481_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_408 ec23643_7481_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_693 e (ec23643_7481_1_800 e)

private theorem ec23643_7481_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_408 ec23643_7481_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_829 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec23643_7481_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24)) (Nat.add ec23643_7481_1_371 ec23643_7481_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_749 e (ec23643_7481_1_739 e)

private theorem ec23643_7481_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_7481_1_75 (ec23643_7481_1_208 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_328 ec23643_7481_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_816 e (ec23643_7481_1_677 e)

private theorem ec23643_7481_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_489 ec23643_7481_1_569) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_489 ec23643_7481_1_569 Bool.false Bool.false (ec23643_7481_1_828 e)

private theorem ec23643_7481_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 4915199)) ec23643_7481_1_477) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_477 Bool.false (nat_lit 4915199) (ec23643_7481_1_830 e)

private theorem ec23643_7481_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_450 e) ec23643_7481_1_346 → @Eq Real (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) (ec23643_7481_1_450 e) ec23643_7481_1_482 ec23643_7481_1_346 (ec23643_7481_1_831 e)

private theorem ec23643_7481_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_363 ec23643_7481_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_768 e (ec23643_7481_1_735 e)

private theorem ec23643_7481_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_363 ec23643_7481_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_836 e (ec23643_7481_1_301 e).2.1

private theorem ec23643_7481_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_518 ec23643_7481_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_701 e (ec23643_7481_1_813 e)

private theorem ec23643_7481_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_479) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_479 Bool.false (nat_lit 1638399) (ec23643_7481_1_837 e)

private theorem ec23643_7481_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_594 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_585 ec23643_7481_1_594) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_585 ec23643_7481_1_594 Bool.false Bool.false (ec23643_7481_1_838 e)

private theorem ec23643_7481_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_483 ec23643_7481_1_520) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_483 ec23643_7481_1_520 Bool.false Bool.false (ec23643_7481_1_839 e)

private theorem ec23643_7481_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_328 ec23643_7481_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_832 e (ec23643_7481_1_657 e ec_h0)

private theorem ec23643_7481_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 3251724)) ec23643_7481_1_478) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_635 e ec23643_7481_1_478 Bool.true (nat_lit 3251724) (ec23643_7481_1_842 e ec_h0)

private theorem ec23643_7481_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) (Nat.add ec23643_7481_1_362 ec23643_7481_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_769 e (ec23643_7481_1_756 e)

private theorem ec23643_7481_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_385 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_726 e (ec23643_7481_1_810 e)

private theorem ec23643_7481_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_484 ec23643_7481_1_516) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_633 e ec23643_7481_1_484 ec23643_7481_1_516 Bool.true Bool.true (ec23643_7481_1_843 e ec_h0)

private theorem ec23643_7481_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_50 (ec23643_7481_1_299 e)) (Nat.add ec23643_7481_1_319 ec23643_7481_1_379) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_811 e (ec23643_7481_1_727 e)

private theorem ec23643_7481_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_495 ec23643_7481_1_372) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_785 e (ec23643_7481_1_745 e)

private theorem ec23643_7481_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_495 ec23643_7481_1_372) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_848 e ((ec23643_7481_1_384 e).2.2.2.2.2.2.2.2.2.2.1 (ec23643_7481_1_647 e))

private theorem ec23643_7481_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_559 Bool.false (nat_lit 1638399) (ec23643_7481_1_849 e)

private theorem ec23643_7481_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_252 e) (ec23643_7481_1_237 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_369 ec23643_7481_1_343) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_754 e (ec23643_7481_1_788 e)

private theorem ec23643_7481_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_369 ec23643_7481_1_343) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_851 e (ec23643_7481_1_246 e).2

private theorem ec23643_7481_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_461 Bool.false (nat_lit 1638399) (ec23643_7481_1_852 e)

private theorem ec23643_7481_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_571 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_464 ec23643_7481_1_571) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_464 ec23643_7481_1_571 Bool.false Bool.false (ec23643_7481_1_853 e)

private theorem ec23643_7481_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec23643_7481_1_485 e) (ec23643_7481_1_460 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_339 ec23643_7481_1_354) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_802 e (ec23643_7481_1_772 e)

private theorem ec23643_7481_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e))) (Nat.add ec23643_7481_1_345 ec23643_7481_1_347) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_795 e (ec23643_7481_1_780 e)

private theorem ec23643_7481_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_485 e) ec23643_7481_1_341 → @Eq Real (ec23643_7481_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_453 ec23643_7481_1_341) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e)) (ec23643_7481_1_485 e) ec23643_7481_1_453 ec23643_7481_1_341 (ec23643_7481_1_856 e)

private theorem ec23643_7481_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_350 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_778 e (ec23643_7481_1_810 e)

private theorem ec23643_7481_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_7481_1_215 ec23643_7481_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_340 ec23643_7481_1_331) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_812 e (ec23643_7481_1_808 e)

private theorem ec23643_7481_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_340 ec23643_7481_1_331) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_859 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec23643_7481_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 49151)) ec23643_7481_1_444) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_444 Bool.true (nat_lit 49151) (ec23643_7481_1_860 e)

private theorem ec23643_7481_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_396 ec23643_7481_1_466) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_722 e (ec23643_7481_1_845 e)

private theorem ec23643_7481_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_396 ec23643_7481_1_466) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_862 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec23643_7481_1_206 e)).2.1 ((ec23643_7481_1_145 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_7481_1_1 e)).1))

private theorem ec23643_7481_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_503 ec23643_7481_1_481) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_758 e (ec23643_7481_1_834 e)

private theorem ec23643_7481_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24999)) ec23643_7481_1_555) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_555 Bool.true (nat_lit 24999) (ec23643_7481_1_863 e)

private theorem ec23643_7481_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_556 ec23643_7481_1_575) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_556 ec23643_7481_1_575 Bool.true Bool.false (ec23643_7481_1_865 e)

private theorem ec23643_7481_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_835 e (ec23643_7481_1_781 e)

private theorem ec23643_7481_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_494 ec23643_7481_1_493) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_822 e (ec23643_7481_1_825 e)

private theorem ec23643_7481_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_867 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_7481_1_448 e) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 2) (ec23643_7481_1_468 e) ((by decide +kernel))).1 (ec23643_7481_1_647 e))

private theorem ec23643_7481_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_547) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_547 Bool.false (nat_lit 1638399) (ec23643_7481_1_869 e)

private theorem ec23643_7481_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_549 ec23643_7481_1_501) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_549 ec23643_7481_1_501 Bool.false Bool.false (ec23643_7481_1_870 e)

private theorem ec23643_7481_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_356 ec23643_7481_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_776 e (ec23643_7481_1_844 e)

private theorem ec23643_7481_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_348 e) (ec23643_7481_1_335 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_349 ec23643_7481_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_779 e (ec23643_7481_1_847 e)

private theorem ec23643_7481_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_349 ec23643_7481_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_873 e (ec23643_7481_1_336 e)

private theorem ec23643_7481_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24)) ec23643_7481_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_517 Bool.false (nat_lit 24) (ec23643_7481_1_874 e)

private theorem ec23643_7481_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_356 ec23643_7481_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_872 e ((ec23643_7481_1_454 e).2.2.2.2.2.2.2.2.2.2.1 ((ec23643_7481_1_454 e).1 ((ec23643_7481_1_301 e).1 ((ec23643_7481_1_263 e).1 ((ec23643_7481_1_149 e).1 (ec23643_7481_1_308 e ec_h0)))) (ec23643_7481_1_650 e)))

private theorem ec23643_7481_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_484 ec23643_7481_1_516) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_846 e ec_h0 (ec23643_7481_1_807 e ec_h0)

private theorem ec23643_7481_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_522) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_635 e ec23643_7481_1_522 Bool.false (nat_lit 1638399) (ec23643_7481_1_876 e ec_h0)

private theorem ec23643_7481_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_566 ec23643_7481_1_560) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_796 e (ec23643_7481_1_850 e)

private theorem ec23643_7481_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_367 ec23643_7481_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_767 e (ec23643_7481_1_858 e)

private theorem ec23643_7481_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_453 ec23643_7481_1_341) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_857 e (ec23643_7481_1_794 e)

private theorem ec23643_7481_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_367 ec23643_7481_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_880 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec23643_7481_1_348 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_348 e) (ec23643_7481_1_650 e)))

private theorem ec23643_7481_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24)) ec23643_7481_1_507) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_507 Bool.true (nat_lit 24) (ec23643_7481_1_882 e)

private theorem ec23643_7481_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_497 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_512 ec23643_7481_1_497) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_512 ec23643_7481_1_497 Bool.true Bool.true (ec23643_7481_1_883 e)

private theorem ec23643_7481_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_453 ec23643_7481_1_341) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_881 e ((ec23643_7481_1_472 e).2.2.2.2.2.2.2.2.2.2.1 (ec23643_7481_1_651 e))

private theorem ec23643_7481_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_499) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_499 Bool.false (nat_lit 1638399) (ec23643_7481_1_885 e)

private theorem ec23643_7481_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_498 ec23643_7481_1_567) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_806 e (ec23643_7481_1_864 e)

private theorem ec23643_7481_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_342 ec23643_7481_1_449) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_821 e (ec23643_7481_1_861 e)

private theorem ec23643_7481_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_515 ec23643_7481_1_582) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_723 e (ec23643_7481_1_879 e)

private theorem ec23643_7481_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_489 ec23643_7481_1_569) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_833 e (ec23643_7481_1_868 e)

private theorem ec23643_7481_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_581 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_580 ec23643_7481_1_581) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_580 ec23643_7481_1_581 Bool.false Bool.false (ec23643_7481_1_890 e)

private theorem ec23643_7481_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_483 ec23643_7481_1_520) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_841 e (ec23643_7481_1_875 e)

private theorem ec23643_7481_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_585 ec23643_7481_1_594) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_840 e (ec23643_7481_1_889 e)

private theorem ec23643_7481_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_610 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_611 ec23643_7481_1_610) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_611 ec23643_7481_1_610 Bool.false Bool.true (ec23643_7481_1_893 e)

private theorem ec23643_7481_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_549 ec23643_7481_1_501) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_871 e (ec23643_7481_1_886 e)

private theorem ec23643_7481_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_464 ec23643_7481_1_571) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_854 e (ec23643_7481_1_892 e)

private theorem ec23643_7481_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_512 ec23643_7481_1_497) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_884 e (ec23643_7481_1_888 e)

private theorem ec23643_7481_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_579 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_573 ec23643_7481_1_579) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_573 ec23643_7481_1_579 Bool.true Bool.false (ec23643_7481_1_897 e)

private theorem ec23643_7481_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_580 ec23643_7481_1_581) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_891 e (ec23643_7481_1_887 e)

private theorem ec23643_7481_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_556 ec23643_7481_1_575) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_866 e (ec23643_7481_1_895 e)

private theorem ec23643_7481_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_593 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_588 ec23643_7481_1_593) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_588 ec23643_7481_1_593 Bool.true Bool.true (ec23643_7481_1_900 e)

private theorem ec23643_7481_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_573 ec23643_7481_1_579) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_898 e (ec23643_7481_1_896 e)

private theorem ec23643_7481_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_603 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_597 ec23643_7481_1_603) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_597 ec23643_7481_1_603 Bool.true Bool.false (ec23643_7481_1_902 e)

private theorem ec23643_7481_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_597 ec23643_7481_1_603) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_903 e (ec23643_7481_1_899 e)

private theorem ec23643_7481_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_648 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_641 ec23643_7481_1_648 Bool.true Bool.true (ec23643_7481_1_904 e)

private theorem ec23643_7481_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec23643_7481_1_459 e) (ec23643_7481_1_480 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec23643_7481_1_459 e) (ec23643_7481_1_480 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (Nat.add ec23643_7481_1_492 ec23643_7481_1_558) (ec23643_7481_1_669 e ec_h0 (ec23643_7481_1_536 e ec23643_7481_1_441 ec23643_7481_1_467 Bool.false Bool.false (ec23643_7481_1_536 e ec23643_7481_1_292 ec23643_7481_1_334 Bool.false Bool.false (ec23643_7481_1_544 e ec23643_7481_1_288 Bool.false (nat_lit 349) (ec23643_7481_1_538 e ec23643_7481_1_72 ec23643_7481_1_177 ec23643_7481_1_175 ec23643_7481_1_233 (ec23643_7481_1_540 e ec23643_7481_1_50 ec23643_7481_1_158 (nat_lit 100) (ec23643_7481_1_529 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145600)) (ec23643_7481_1_643 e))) (ec23643_7481_1_524 e ec23643_7481_1_89 ec23643_7481_1_177 (ec23643_7481_1_390 e) (ec23643_7481_1_600 e)) ec23643_7481_1_258)) (ec23643_7481_1_544 e ec23643_7481_1_322 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_7481_1_526 e) (ec23643_7481_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec23643_7481_1_70 e)) ec23643_7481_1_253 ec23643_7481_1_201 (ec23643_7481_1_529 e ec23643_7481_1_127 (ec23643_7481_1_231 e) (ec23643_7481_1_487 e) (ec23643_7481_1_532 e)) (ec23643_7481_1_537 e (ec23643_7481_1_70 e) ec23643_7481_1_191 (nat_lit 3) (ec23643_7481_1_638 e)) (ec23643_7481_1_149 e).2.1))) (ec23643_7481_1_536 e ec23643_7481_1_324 ec23643_7481_1_386 Bool.false Bool.false (ec23643_7481_1_544 e ec23643_7481_1_307 Bool.false (nat_lit 49) (ec23643_7481_1_538 e (ec23643_7481_1_101 e) (ec23643_7481_1_223 e) ec23643_7481_1_204 ec23643_7481_1_244 (ec23643_7481_1_540 e (ec23643_7481_1_70 e) ec23643_7481_1_187 (nat_lit 10) (ec23643_7481_1_529 e ec23643_7481_1_34 (ec23643_7481_1_70 e) ec23643_7481_1_272 (ec23643_7481_1_616 e))) (ec23643_7481_1_524 e ec23643_7481_1_108 (ec23643_7481_1_223 e) (ec23643_7481_1_446 e) (ec23643_7481_1_587 e)) (ec23643_7481_1_161 e))) (ec23643_7481_1_544 e ec23643_7481_1_381 Bool.false (nat_lit 49) (ec23643_7481_1_539 e (ec23643_7481_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_231 e) ec23643_7481_1_214) ec23643_7481_1_241 ec23643_7481_1_304 (ec23643_7481_1_529 e ec23643_7481_1_108 (ec23643_7481_1_223 e) (ec23643_7481_1_446 e) (ec23643_7481_1_587 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_7481_1_526 e) (ec23643_7481_1_231 e) ec23643_7481_1_214 ec23643_7481_1_251 ec23643_7481_1_190 (ec23643_7481_1_524 e ec23643_7481_1_127 (ec23643_7481_1_231 e) (ec23643_7481_1_487 e) (ec23643_7481_1_532 e)) (ec23643_7481_1_537 e ec23643_7481_1_188 ec23643_7481_1_174 (nat_lit 2) (ec23643_7481_1_524 e ec23643_7481_1_7 ec23643_7481_1_188 ec23643_7481_1_115 (ec23643_7481_1_637 e)))) (ec23643_7481_1_249 e (ec23643_7481_1_206 e) (ec23643_7481_1_364 e ec_h0) (ec23643_7481_1_762 e (ec23643_7481_1_905 e (ec23643_7481_1_894 e (ec23643_7481_1_901 e (ec23643_7481_1_633 e ec23643_7481_1_568 ec23643_7481_1_570 Bool.true Bool.true (ec23643_7481_1_633 e ec23643_7481_1_458 ec23643_7481_1_523 Bool.true Bool.false (ec23643_7481_1_635 e ec23643_7481_1_455 Bool.true (nat_lit 1638399) (ec23643_7481_1_855 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec23643_7481_1_480 e) (ec23643_7481_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec23643_7481_1_459 e) (ec23643_7481_1_480 e) h) (ec23643_7481_1_651 e)))) (ec23643_7481_1_878 e ec_h0)) (ec23643_7481_1_877 e ec_h0)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma pay (hw : w.Valid) {a b : ℝ} (ha : a ≤ 3)
    (hb : (e.stepPrec w.H/4) * e.mass / 2 ≤ b) :
    e.setup.cost * (e.setup.L + (e.s:ℝ)^2*w.H*a) ≤ e.tick * b := by
  change (((e.s:ℝ)^3)^10)^100 * (e.quota + _) ≤ _
  have hpos := e.quota_pos.le.trans (charge_floor hw)
  apply le_trans (b := (((e.s:ℝ)^3)^10)^100 * (w.H + (e.s:ℝ)^2*w.H*3))
  · gcongr
    exact charge_floor hw
  apply le_trans _ (mul_le_mul_of_nonneg_left hb e.tick_nonneg)
  unfold Config.stepPrec
  have base :
      (((e.s:ℝ)^3)^10)^100 * (1 + (e.s:ℝ)^2*3) ≤
        e.tick * (exp ((e.s:ℝ)^10) / 4 * e.mass / 2) := by
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec23643_7481_1_459 e) (ec23643_7481_1_480 e)) (ec23643_7481_1_906 e ec_h0)))
  first | (convert mul_le_mul_of_nonneg_right base hpos using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right base hpos).trans (le_of_eq (by ring)))

omit [Big e] in
private lemma eval_family {K : Type} [Field K] (σ : qbar →+* K) (x : Param w z → K) :
    (formatted (polyMachine w z).full).map (MvPolynomial.eval₂Hom σ x) =
      formatted (family w z σ x).full := by
  rw [map_formatted, Machine.map_full, eval_polyMachine]

private theorem ec23643_8471_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec23643_8471_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (ec23643_8471_1_55 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec23643_8471_1_55 e)

private theorem ec23643_8471_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_105 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_110 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_112 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_8471_1_78 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_8471_1_78 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec23643_8471_1_78

private theorem ec23643_8471_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s ec23643_8471_1_60 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_135 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec23643_8471_1_72 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s ec23643_8471_1_72 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_144 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 15924) ec23643_8471_1_60 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (ec23643_8471_1_55 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_90 e ec23643_8471_1_25 ((by decide +kernel))

private theorem ec23643_8471_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (ec23643_8471_1_55 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_255 e).2

private theorem ec23643_8471_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_90 e ec23643_8471_1_26 ((by decide +kernel))).2.2.1

private theorem ec23643_8471_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_258 e).2.1

private theorem ec23643_8471_1_286 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_8471_1_283)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_8471_1_283)) ec23643_8471_1_283) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec23643_8471_1_283

private theorem ec23643_8471_1_287 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_8471_1_283)) ec23643_8471_1_283 :=
  ec23643_8471_1_286.2

private theorem ec23643_8471_1_288 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_8471_1_283) :=
  ec23643_8471_1_286.1

private theorem ec23643_8471_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_8471_1_306 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_306 e))) (ec23643_8471_1_306 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec23643_8471_1_306 e)

private theorem ec23643_8471_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_306 e))) (ec23643_8471_1_306 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_314 e).2

private theorem ec23643_8471_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_8471_1_336 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_336 e))) (ec23643_8471_1_336 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec23643_8471_1_336 e)

private theorem ec23643_8471_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_336 e))) (ec23643_8471_1_336 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_341 e).2

private theorem ec23643_8471_1_376 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_8471_1_283) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_8471_1_49)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec23643_8471_1_283 ec23643_8471_1_49 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec23643_8471_1_410 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 ec23643_8471_1_72 ec23643_8471_1_378 :=
  ec23643_8471_1_136 ec23643_8471_1_378

private theorem ec23643_8471_1_412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_72 d) :=
  ec23643_8471_1_121 ec23643_8471_1_378

private theorem ec23643_8471_1_413 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_72 d) :=
  ec23643_8471_1_110 ec23643_8471_1_378

private theorem ec23643_8471_1_414 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 d t :=
  ec23643_8471_1_105 ec23643_8471_1_378

private theorem ec23643_8471_1_419 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_8471_1_411

private theorem ec23643_8471_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402

private theorem ec23643_8471_1_424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 ec23643_8471_1_38 ec23643_8471_1_402 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402

private theorem ec23643_8471_1_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402

private theorem ec23643_8471_1_428 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_8471_1_425

private theorem ec23643_8471_1_429 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_8471_1_425

private theorem ec23643_8471_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) ec23643_8471_1_43 (ec23643_8471_1_420 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)

private theorem ec23643_8471_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294582732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294582732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294582732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_43 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)

private theorem ec23643_8471_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294582732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294582732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294582732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_43 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)

private theorem ec23643_8471_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_441 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_441 e)

private theorem ec23643_8471_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_441 e)

private theorem ec23643_8471_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_284) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec23643_8471_1_284 (ec23643_8471_1_55 e) (ec23643_8471_1_15 e ec_h0) ec23643_8471_1_288

private theorem ec23643_8471_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LT.lt Real Real.instLT (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LE.le Real Real.instLE (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LE.le Real Real.instLE (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LE.le Real Real.instLE (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_317 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_346 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_317 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_346 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)

private theorem ec23643_8471_1_462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_463 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 ec23643_8471_1_72 ec23643_8471_1_433 :=
  ec23643_8471_1_136 ec23643_8471_1_433

private theorem ec23643_8471_1_464 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 ec23643_8471_1_60 ec23643_8471_1_434 :=
  ec23643_8471_1_113 ec23643_8471_1_434

private theorem ec23643_8471_1_467 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_72 d) :=
  ec23643_8471_1_110 ec23643_8471_1_433

private theorem ec23643_8471_1_468 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 ec23643_8471_1_71 ec23643_8471_1_435 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 d t :=
  ec23643_8471_1_103 ec23643_8471_1_434

private theorem ec23643_8471_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_472 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_60 d) :=
  ec23643_8471_1_124 ec23643_8471_1_434

private theorem ec23643_8471_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_72 d) :=
  ec23643_8471_1_121 ec23643_8471_1_433

private theorem ec23643_8471_1_476 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 d t :=
  ec23643_8471_1_105 ec23643_8471_1_433

private theorem ec23643_8471_1_477 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_60 d) :=
  ec23643_8471_1_134 ec23643_8471_1_434

private theorem ec23643_8471_1_479 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_8471_1_466

private theorem ec23643_8471_1_480 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_8471_1_475 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_8471_1_475 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec23643_8471_1_475

private theorem ec23643_8471_1_481 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_8471_1_466

private theorem ec23643_8471_1_482 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_8471_1_475

private theorem ec23643_8471_1_484 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_8471_1_465

private theorem ec23643_8471_1_485 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_8471_1_475

private theorem ec23643_8471_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_8471_1_465

private theorem ec23643_8471_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_66 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_66 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) ec23643_8471_1_67 (ec23643_8471_1_457 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) ec23643_8471_1_66 (ec23643_8471_1_459 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_498 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_498 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_498 e)

private theorem ec23643_8471_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_497 e)

private theorem ec23643_8471_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) ec23643_8471_1_64 (ec23643_8471_1_514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_523 e)

private theorem ec23643_8471_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294587852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294587852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) ec23643_8471_1_73 (ec23643_8471_1_520 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294587852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294587852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294587852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294587852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_535 e)

private theorem ec23643_8471_1_539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_535 e)

private theorem ec23643_8471_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) ec23643_8471_1_49 ec23643_8471_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_158) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_523 e) ec23643_8471_1_49 ec23643_8471_1_158

private theorem ec23643_8471_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_114 (ec23643_8471_1_542 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_452 e).1 (ec23643_8471_1_314 e).1 (ec23643_8471_1_341 e).1

private theorem ec23643_8471_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 ec23643_8471_1_33 ec23643_8471_1_285 :=
  ec23643_8471_1_414 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_285 ec23643_8471_1_410

private theorem ec23643_8471_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_478 e) ec23643_8471_1_295) (ec23643_8471_1_478 e) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_8471_1_478 e) ec23643_8471_1_295 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_8471_1_275 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec23643_8471_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 ec23643_8471_1_20 ec23643_8471_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 ec23643_8471_1_20 ec23643_8471_1_293 ec23643_8471_1_157 ec23643_8471_1_424

private theorem ec23643_8471_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) ec23643_8471_1_21 ec23643_8471_1_160 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) ec23643_8471_1_21 (ec23643_8471_1_336 e) ec23643_8471_1_160 (ec23643_8471_1_437 e)

private theorem ec23643_8471_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_134 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_124 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_103 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) ec23643_8471_1_60 (ec23643_8471_1_575 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_113 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_582 e)

private theorem ec23643_8471_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_582 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_582 e)

private theorem ec23643_8471_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_582 e)

private theorem ec23643_8471_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_126 (ec23643_8471_1_586 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294602240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294602240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_126 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294602240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294602240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294602240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294602240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_126 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 ec23643_8471_1_33 ec23643_8471_1_401 :=
  ec23643_8471_1_476 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_401 ec23643_8471_1_463

private theorem ec23643_8471_1_600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 ec23643_8471_1_37 ec23643_8471_1_403 :=
  ec23643_8471_1_462 ec23643_8471_1_37 ec23643_8471_1_22 ec23643_8471_1_403 ec23643_8471_1_469

private theorem ec23643_8471_1_601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 ec23643_8471_1_34 ec23643_8471_1_399 :=
  ec23643_8471_1_470 ec23643_8471_1_34 ec23643_8471_1_22 ec23643_8471_1_399 ec23643_8471_1_464

private theorem ec23643_8471_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) ec23643_8471_1_35 (ec23643_8471_1_587 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)

private theorem ec23643_8471_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)

private theorem ec23643_8471_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)

private theorem ec23643_8471_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_317 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_346 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_452 e).2.2.2.2.2.2.2.2.2.2.1 (ec23643_8471_1_564 e)

private theorem ec23643_8471_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 ec23643_8471_1_16 ec23643_8471_1_190 :=
  ec23643_8471_1_414 ec23643_8471_1_16 ec23643_8471_1_23 ec23643_8471_1_190 ec23643_8471_1_565

private theorem ec23643_8471_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) ec23643_8471_1_49 ec23643_8471_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_596 e ec23643_8471_1_49 ec23643_8471_1_193

private theorem ec23643_8471_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) ec23643_8471_1_29 (ec23643_8471_1_416 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_495 e ec23643_8471_1_29 (ec23643_8471_1_96 e) (ec23643_8471_1_416 e) (ec23643_8471_1_503 e)

private theorem ec23643_8471_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) ec23643_8471_1_31 (ec23643_8471_1_315 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_496 e ec23643_8471_1_31 (ec23643_8471_1_328 e) (ec23643_8471_1_315 e) (ec23643_8471_1_501 e)

private theorem ec23643_8471_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_107 (ec23643_8471_1_613 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 246280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 246280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_107 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 246280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 246280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_107 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 246280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 246280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_248 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_248 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_248 (ec23643_8471_1_614 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) ec23643_8471_1_49 ec23643_8471_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_177) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_623 e ec23643_8471_1_49 ec23643_8471_1_177

private theorem ec23643_8471_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) ec23643_8471_1_30 (ec23643_8471_1_408 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_522 e ec23643_8471_1_30 (ec23643_8471_1_329 e) (ec23643_8471_1_408 e) (ec23643_8471_1_524 e)

private theorem ec23643_8471_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) ec23643_8471_1_40 (ec23643_8471_1_421 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_532 e ec23643_8471_1_40 (ec23643_8471_1_368 e) (ec23643_8471_1_421 e) (ec23643_8471_1_533 e)

private theorem ec23643_8471_1_644 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 ec23643_8471_1_11 ec23643_8471_1_169 :=
  ec23643_8471_1_470 ec23643_8471_1_11 ec23643_8471_1_292 ec23643_8471_1_169 ec23643_8471_1_601

private theorem ec23643_8471_1_645 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 ec23643_8471_1_17 ec23643_8471_1_192 :=
  ec23643_8471_1_462 ec23643_8471_1_17 ec23643_8471_1_293 ec23643_8471_1_192 ec23643_8471_1_600

private theorem ec23643_8471_1_646 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 ec23643_8471_1_16 ec23643_8471_1_190 :=
  ec23643_8471_1_476 ec23643_8471_1_16 ec23643_8471_1_293 ec23643_8471_1_190 ec23643_8471_1_599

private theorem ec23643_8471_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec23643_8471_1_537 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec23643_8471_1_478 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec23643_8471_1_537 e) (ec23643_8471_1_478 e) Bool.false (nat_lit 1) (nat_lit 1) (ec23643_8471_1_567 e)

private theorem ec23643_8471_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec23643_8471_1_78 (ec23643_8471_1_96 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_8471_1_112 ec23643_8471_1_299 (ec23643_8471_1_96 e) (ec23643_8471_1_112 ec23643_8471_1_283 ec23643_8471_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23643_8471_1_283 ec23643_8471_1_78 ec23643_8471_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23643_8471_1_299 ec23643_8471_1_283 ec23643_8471_1_287)) (ec23643_8471_1_449 e ec_h0)

private theorem ec23643_8471_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) ec23643_8471_1_9 ec23643_8471_1_159 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_496 e ec23643_8471_1_9 (ec23643_8471_1_96 e) ec23643_8471_1_159 (ec23643_8471_1_612 e)

private theorem ec23643_8471_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_62 ec23643_8471_1_450 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_547 e ec23643_8471_1_62 (ec23643_8471_1_364 e) ec23643_8471_1_450 (ec23643_8471_1_549 e)

private theorem ec23643_8471_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) ec23643_8471_1_12 ec23643_8471_1_166 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_495 e ec23643_8471_1_12 (ec23643_8471_1_329 e) ec23643_8471_1_166 (ec23643_8471_1_611 e)

private theorem ec23643_8471_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) ec23643_8471_1_7 (ec23643_8471_1_356 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_522 e ec23643_8471_1_7 ec23643_8471_1_49 (ec23643_8471_1_356 e) (ec23643_8471_1_640 e)

private theorem ec23643_8471_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_64 ec23643_8471_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_521 e ec23643_8471_1_7 ec23643_8471_1_49 (ec23643_8471_1_356 e) (ec23643_8471_1_640 e)

private theorem ec23643_8471_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) ec23643_8471_1_19 ec23643_8471_1_185 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_532 e ec23643_8471_1_19 (ec23643_8471_1_336 e) ec23643_8471_1_185 (ec23643_8471_1_643 e)

private theorem ec23643_8471_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) ec23643_8471_1_34 (ec23643_8471_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_580 e ec23643_8471_1_34 ec23643_8471_1_292 (ec23643_8471_1_563 e) (ec23643_8471_1_581 e)

private theorem ec23643_8471_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_27 ec23643_8471_1_316 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_547 e ec23643_8471_1_27 ec23643_8471_1_293 ec23643_8471_1_316 (ec23643_8471_1_651 e)

private theorem ec23643_8471_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_61 (ec23643_8471_1_566 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_591 e ec23643_8471_1_61 (ec23643_8471_1_368 e) (ec23643_8471_1_566 e) (ec23643_8471_1_589 e)

private theorem ec23643_8471_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) ec23643_8471_1_18 (ec23643_8471_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) ec23643_8471_1_18 (ec23643_8471_1_478 e) (ec23643_8471_1_544 e) (ec23643_8471_1_603 e)

private theorem ec23643_8471_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_289 (ec23643_8471_1_665 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_289 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_289 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) ec23643_8471_1_49 ec23643_8471_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_674 e ec23643_8471_1_49 ec23643_8471_1_327

private theorem ec23643_8471_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_3 ec23643_8471_1_173 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_547 e ec23643_8471_1_3 ec23643_8471_1_99 ec23643_8471_1_173 (ec23643_8471_1_662 e)

private theorem ec23643_8471_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_68 (ec23643_8471_1_568 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_619 e ec23643_8471_1_68 (ec23643_8471_1_487 e) (ec23643_8471_1_568 e) (ec23643_8471_1_615 e)

private theorem ec23643_8471_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_231 (ec23643_8471_1_588 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_231 ec23643_8471_1_283 (ec23643_8471_1_588 e) (ec23643_8471_1_631 e)

private theorem ec23643_8471_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) ec23643_8471_1_11 ec23643_8471_1_169 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_580 e ec23643_8471_1_11 (ec23643_8471_1_541 e) ec23643_8471_1_169 (ec23643_8471_1_659 e)

private theorem ec23643_8471_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_114 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_550 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_8471_1_678 e)

private theorem ec23643_8471_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_41 (ec23643_8471_1_518 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_591 e ec23643_8471_1_41 (ec23643_8471_1_335 e) (ec23643_8471_1_518 e) (ec23643_8471_1_663 e)

private theorem ec23643_8471_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_32 (ec23643_8471_1_562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_619 e ec23643_8471_1_32 ec23643_8471_1_23 (ec23643_8471_1_562 e) (ec23643_8471_1_679 e)

private theorem ec23643_8471_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_8 ec23643_8471_1_155 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_591 e ec23643_8471_1_8 (ec23643_8471_1_487 e) ec23643_8471_1_155 (ec23643_8471_1_683 e)

private theorem ec23643_8471_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_170 (ec23643_8471_1_570 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_170 ec23643_8471_1_299 (ec23643_8471_1_570 e) (ec23643_8471_1_680 e)

private theorem ec23643_8471_1_687 :
    @LT.lt Real Real.instLT ec23643_8471_1_302 ec23643_8471_1_83 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 (Nat.add ec23643_8471_1_162 ec23643_8471_1_120) ec23643_8471_1_302 ec23643_8471_1_83 (Nat.mul (nat_lit 10) ec23643_8471_1_141) (Nat.mul (nat_lit 7) ec23643_8471_1_69) (ec23643_8471_1_429 ec23643_8471_1_293 ec23643_8471_1_141 (nat_lit 10) (ec23643_8471_1_426 ec23643_8471_1_20 ec23643_8471_1_293 ec23643_8471_1_157 ec23643_8471_1_424)) (ec23643_8471_1_428 ec23643_8471_1_49 ec23643_8471_1_69 (nat_lit 7) (ec23643_8471_1_423 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_8471_1_572)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_8471_1_425 ec23643_8471_1_305 ec23643_8471_1_93 ec23643_8471_1_162 ec23643_8471_1_120 (ec23643_8471_1_428 ec23643_8471_1_293 ec23643_8471_1_108 (nat_lit 100) (ec23643_8471_1_423 ec23643_8471_1_20 ec23643_8471_1_293 ec23643_8471_1_157 ec23643_8471_1_424)) (ec23643_8471_1_429 ec23643_8471_1_49 ec23643_8471_1_70 (nat_lit 70) (ec23643_8471_1_426 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_8471_1_572)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec23643_8471_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_126 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_593 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294602240)) (ec23643_8471_1_685 e)

private theorem ec23643_8471_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_5 ec23643_8471_1_172 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_619 e ec23643_8471_1_5 (ec23643_8471_1_541 e) ec23643_8471_1_172 (ec23643_8471_1_684 e)

private theorem ec23643_8471_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_119 (ec23643_8471_1_531 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_119 (ec23643_8471_1_328 e) (ec23643_8471_1_531 e) (ec23643_8471_1_686 e)

private theorem ec23643_8471_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_107 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_617 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 246280)) (ec23643_8471_1_689 e)

private theorem ec23643_8471_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_280 (ec23643_8471_1_661 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_280 (ec23643_8471_1_368 e) (ec23643_8471_1_661 e) (ec23643_8471_1_666 e)

private theorem ec23643_8471_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) (ec23643_8471_1_96 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_248 ec23643_8471_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_629 e ec23643_8471_1_58 (ec23643_8471_1_96 e) (ec23643_8471_1_512 e) (ec23643_8471_1_690 e)

private theorem ec23643_8471_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_58 (ec23643_8471_1_512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_58 (ec23643_8471_1_96 e) (ec23643_8471_1_512 e) (ec23643_8471_1_690 e)

private theorem ec23643_8471_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_39 (ec23643_8471_1_415 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_39 ec23643_8471_1_293 (ec23643_8471_1_415 e) (ec23643_8471_1_694 e)

private theorem ec23643_8471_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_2 ec23643_8471_1_161 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_2 (ec23643_8471_1_329 e) ec23643_8471_1_161 (ec23643_8471_1_695 e)

private theorem ec23643_8471_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_248 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_629 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43200)) (ec23643_8471_1_696 e)

private theorem ec23643_8471_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_263 (ec23643_8471_1_658 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_263 (ec23643_8471_1_335 e) (ec23643_8471_1_658 e) (ec23643_8471_1_692 e)

private theorem ec23643_8471_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_245 (ec23643_8471_1_654 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_245 (ec23643_8471_1_487 e) (ec23643_8471_1_654 e) (ec23643_8471_1_698 e)

private theorem ec23643_8471_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_209 (ec23643_8471_1_642 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_209 (ec23643_8471_1_478 e) (ec23643_8471_1_642 e) (ec23643_8471_1_699 e)

private theorem ec23643_8471_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_156 (ec23643_8471_1_626 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_156 ec23643_8471_1_276 (ec23643_8471_1_626 e) (ec23643_8471_1_700 e)

private theorem ec23643_8471_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_132 (ec23643_8471_1_561 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_132 (ec23643_8471_1_537 e) (ec23643_8471_1_561 e) (ec23643_8471_1_701 e)

private theorem ec23643_8471_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_56 (ec23643_8471_1_517 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_56 (ec23643_8471_1_300 e) (ec23643_8471_1_517 e) (ec23643_8471_1_702 e)

private theorem ec23643_8471_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_8471_1_336 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_289 ec23643_8471_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_670 e ec23643_8471_1_28 (ec23643_8471_1_336 e) (ec23643_8471_1_407 e) (ec23643_8471_1_703 e)

private theorem ec23643_8471_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_28 (ec23643_8471_1_407 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_28 (ec23643_8471_1_336 e) (ec23643_8471_1_407 e) (ec23643_8471_1_703 e)

private theorem ec23643_8471_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_0 (ec23643_8471_1_360 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_0 ec23643_8471_1_49 (ec23643_8471_1_360 e) (ec23643_8471_1_705 e)

private theorem ec23643_8471_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_289 ec23643_8471_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_667 e ec23643_8471_1_0 ec23643_8471_1_49 (ec23643_8471_1_360 e) (ec23643_8471_1_705 e)

private theorem ec23643_8471_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_516 ec23643_8471_1_488) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_516 ec23643_8471_1_488 Bool.false Bool.false (ec23643_8471_1_676 e ec23643_8471_1_513 Bool.false (nat_lit 65535) (ec23643_8471_1_672 e (ec23643_8471_1_336 e) (ec23643_8471_1_368 e) ec23643_8471_1_338 ec23643_8471_1_417 (ec23643_8471_1_704 e) (ec23643_8471_1_667 e ec23643_8471_1_280 (ec23643_8471_1_368 e) (ec23643_8471_1_661 e) (ec23643_8471_1_666 e)) (ec23643_8471_1_354 e)))

private theorem ec23643_8471_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_604 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_571 ec23643_8471_1_604) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_571 ec23643_8471_1_604 Bool.false Bool.true (ec23643_8471_1_676 e ec23643_8471_1_569 Bool.false (nat_lit 65535) (ec23643_8471_1_672 e (ec23643_8471_1_460 e) (ec23643_8471_1_487 e) ec23643_8471_1_527 ec23643_8471_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23643_8471_1_668 e) (ec23643_8471_1_335 e) (ec23643_8471_1_368 e) ec23643_8471_1_404 ec23643_8471_1_418 (ec23643_8471_1_670 e ec23643_8471_1_263 (ec23643_8471_1_335 e) (ec23643_8471_1_658 e) (ec23643_8471_1_692 e)) (ec23643_8471_1_670 e ec23643_8471_1_280 (ec23643_8471_1_368 e) (ec23643_8471_1_661 e) (ec23643_8471_1_666 e))) (ec23643_8471_1_667 e ec23643_8471_1_245 (ec23643_8471_1_487 e) (ec23643_8471_1_654 e) (ec23643_8471_1_698 e)) (ec23643_8471_1_607 e)))

private theorem ec23643_8471_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_8471_1_335 e) (ec23643_8471_1_306 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_310 ec23643_8471_1_406) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_672 e (ec23643_8471_1_306 e) (ec23643_8471_1_335 e) ec23643_8471_1_310 ec23643_8471_1_406 (ec23643_8471_1_670 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700921876)) (ec23643_8471_1_706 e)) (ec23643_8471_1_667 e ec23643_8471_1_263 (ec23643_8471_1_335 e) (ec23643_8471_1_658 e) (ec23643_8471_1_692 e))

private theorem ec23643_8471_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_310 ec23643_8471_1_406) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_710 e (ec23643_8471_1_318 e)

private theorem ec23643_8471_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_8471_1_540 e) (ec23643_8471_1_478 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_396 ec23643_8471_1_390) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_672 e (ec23643_8471_1_478 e) (ec23643_8471_1_540 e) ec23643_8471_1_396 ec23643_8471_1_390 (ec23643_8471_1_670 e ec23643_8471_1_209 (ec23643_8471_1_478 e) (ec23643_8471_1_642 e) (ec23643_8471_1_699 e)) (ec23643_8471_1_674 e (ec23643_8471_1_537 e) ec23643_8471_1_377 (nat_lit 2) (ec23643_8471_1_667 e ec23643_8471_1_132 (ec23643_8471_1_537 e) (ec23643_8471_1_561 e) (ec23643_8471_1_701 e)))

private theorem ec23643_8471_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec23643_8471_1_537 e) ec23643_8471_1_276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_383 ec23643_8471_1_389) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_675 e (ec23643_8471_1_537 e) ec23643_8471_1_276 ec23643_8471_1_383 ec23643_8471_1_389 (ec23643_8471_1_670 e ec23643_8471_1_132 (ec23643_8471_1_537 e) (ec23643_8471_1_561 e) (ec23643_8471_1_701 e)) (ec23643_8471_1_667 e ec23643_8471_1_156 ec23643_8471_1_276 (ec23643_8471_1_626 e) (ec23643_8471_1_700 e))

private theorem ec23643_8471_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_396 ec23643_8471_1_390) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_712 e (ec23643_8471_1_647 e)

private theorem ec23643_8471_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_8471_1_387 (ec23643_8471_1_364 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (Nat.add ec23643_8471_1_453 ec23643_8471_1_448) ec23643_8471_1_387 (ec23643_8471_1_364 e) (Nat.add ec23643_8471_1_235 ec23643_8471_1_266) (ec23643_8471_1_148 ec23643_8471_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_8471_1_551 e) ec23643_8471_1_99 ec23643_8471_1_313 ec23643_8471_1_235 ec23643_8471_1_266 (ec23643_8471_1_550 e ec23643_8471_1_3 ec23643_8471_1_99 ec23643_8471_1_173 (ec23643_8471_1_662 e)) (ec23643_8471_1_555 e ec23643_8471_1_293 ec23643_8471_1_253 (nat_lit 64) (ec23643_8471_1_550 e ec23643_8471_1_27 ec23643_8471_1_293 ec23643_8471_1_316 (ec23643_8471_1_651 e)))) (ec23643_8471_1_548 e ec23643_8471_1_62 (ec23643_8471_1_364 e) ec23643_8471_1_450 (ec23643_8471_1_549 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_8471_1_558 e ec23643_8471_1_453 ec23643_8471_1_448 Bool.true Bool.true (ec23643_8471_1_558 e ec23643_8471_1_272 ec23643_8471_1_394 Bool.false Bool.true (ec23643_8471_1_557 e ec23643_8471_1_251 Bool.false (nat_lit 9) (ec23643_8471_1_554 e ec23643_8471_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_232 (nat_lit 0) (ec23643_8471_1_548 e ec23643_8471_1_3 ec23643_8471_1_99 ec23643_8471_1_173 (ec23643_8471_1_662 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_8471_1_551 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec23643_8471_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec23643_8471_1_557 e ec23643_8471_1_382 Bool.true (nat_lit 63) (ec23643_8471_1_552 e ec23643_8471_1_302 ec23643_8471_1_83 ec23643_8471_1_260 ec23643_8471_1_223 (ec23643_8471_1_556 e ec23643_8471_1_293 ec23643_8471_1_241 (nat_lit 10) (ec23643_8471_1_548 e ec23643_8471_1_27 ec23643_8471_1_293 ec23643_8471_1_316 (ec23643_8471_1_651 e))) (ec23643_8471_1_555 e ec23643_8471_1_49 ec23643_8471_1_176 (nat_lit 7) (ec23643_8471_1_682 e)) ec23643_8471_1_687))) (ec23643_8471_1_558 e ec23643_8471_1_395 ec23643_8471_1_256 Bool.false Bool.true (ec23643_8471_1_557 e ec23643_8471_1_380 Bool.false (nat_lit 9) (ec23643_8471_1_554 e ec23643_8471_1_85 (ec23643_8471_1_364 e) ec23643_8471_1_226 ec23643_8471_1_268 (ec23643_8471_1_556 e ec23643_8471_1_49 ec23643_8471_1_167 (nat_lit 200) (ec23643_8471_1_548 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_8471_1_678 e))) (ec23643_8471_1_550 e ec23643_8471_1_62 (ec23643_8471_1_364 e) ec23643_8471_1_450 (ec23643_8471_1_549 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec23643_8471_1_85 (ec23643_8471_1_328 e) (ec23643_8471_1_364 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (Nat.add ec23643_8471_1_334 ec23643_8471_1_342) ec23643_8471_1_85 (ec23643_8471_1_328 e) (Nat.mul (nat_lit 200) ec23643_8471_1_138) (ec23643_8471_1_75 ec23643_8471_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_498 e) ec23643_8471_1_49 ec23643_8471_1_138 (nat_lit 200) (ec23643_8471_1_502 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_8471_1_649 e))) (ec23643_8471_1_505 e ec23643_8471_1_31 (ec23643_8471_1_328 e) (ec23643_8471_1_315 e) (ec23643_8471_1_501 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_498 e) ec23643_8471_1_334 ec23643_8471_1_342 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_498 e) ec23643_8471_1_308 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_8471_1_498 e) ec23643_8471_1_78 (ec23643_8471_1_96 e) ec23643_8471_1_168 ec23643_8471_1_194 (ec23643_8471_1_507 e ec23643_8471_1_49 ec23643_8471_1_123 (nat_lit 100) (ec23643_8471_1_505 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_8471_1_649 e))) (ec23643_8471_1_502 e ec23643_8471_1_9 (ec23643_8471_1_96 e) ec23643_8471_1_159 (ec23643_8471_1_612 e)) (ec23643_8471_1_648 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_498 e) (ec23643_8471_1_150 e) (ec23643_8471_1_328 e) ec23643_8471_1_219 ec23643_8471_1_204 (ec23643_8471_1_507 e (ec23643_8471_1_96 e) ec23643_8471_1_189 (nat_lit 2) (ec23643_8471_1_505 e ec23643_8471_1_9 (ec23643_8471_1_96 e) ec23643_8471_1_159 (ec23643_8471_1_612 e))) (ec23643_8471_1_502 e ec23643_8471_1_31 (ec23643_8471_1_328 e) (ec23643_8471_1_315 e) (ec23643_8471_1_501 e)) (ec23643_8471_1_270 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec23643_8471_1_364 e) (ec23643_8471_1_328 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec23643_8471_1_300 e)))))) (ec23643_8471_1_557 e ec23643_8471_1_227 Bool.true (nat_lit 1551) (ec23643_8471_1_552 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_8471_1_551 e)) (ec23643_8471_1_682 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec23643_8471_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec23643_8471_1_492) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_676 e ec23643_8471_1_492 Bool.false (nat_lit 65535) (ec23643_8471_1_711 e)

private theorem ec23643_8471_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_574 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_511 ec23643_8471_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_511 ec23643_8471_1_574 Bool.false Bool.false (ec23643_8471_1_714 e)

private theorem ec23643_8471_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_478 e) ec23643_8471_1_86) (Nat.add ec23643_8471_1_397 ec23643_8471_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_8471_1_668 e) (ec23643_8471_1_478 e) ec23643_8471_1_86 ec23643_8471_1_397 ec23643_8471_1_350 (ec23643_8471_1_667 e ec23643_8471_1_209 (ec23643_8471_1_478 e) (ec23643_8471_1_642 e) (ec23643_8471_1_699 e)) (ec23643_8471_1_677 e (nat_lit 1048576) (ec23643_8471_1_707 e))

private theorem ec23643_8471_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_8471_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec23643_8471_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_388 ec23643_8471_1_349) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_8471_1_668 e) ec23643_8471_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec23643_8471_1_49) ec23643_8471_1_388 ec23643_8471_1_349 (ec23643_8471_1_670 e ec23643_8471_1_156 ec23643_8471_1_276 (ec23643_8471_1_626 e) (ec23643_8471_1_700 e)) (ec23643_8471_1_677 e (nat_lit 3) (ec23643_8471_1_707 e))

private theorem ec23643_8471_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_388 ec23643_8471_1_349) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_719 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec23643_8471_1_276 ec23643_8471_1_49 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))

private theorem ec23643_8471_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ (nat_lit 1)) ec23643_8471_1_490) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_676 e ec23643_8471_1_490 Bool.false (nat_lit 1) (ec23643_8471_1_720 e)

private theorem ec23643_8471_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_8471_1_336 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_8471_1_300 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_371 ec23643_8471_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_672 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_8471_1_300 e)) (ec23643_8471_1_336 e) ec23643_8471_1_371 ec23643_8471_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_668 e) (ec23643_8471_1_300 e) ec23643_8471_1_371 (ec23643_8471_1_667 e ec23643_8471_1_56 (ec23643_8471_1_300 e) (ec23643_8471_1_517 e) (ec23643_8471_1_702 e))) (ec23643_8471_1_667 e ec23643_8471_1_28 (ec23643_8471_1_336 e) (ec23643_8471_1_407 e) (ec23643_8471_1_703 e))

private theorem ec23643_8471_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_371 ec23643_8471_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_722 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_8471_1_300 e))

private theorem ec23643_8471_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add ec23643_8471_1_519 ec23643_8471_1_560) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_8471_1_637 e ec23643_8471_1_519 ec23643_8471_1_560 Bool.true Bool.true (ec23643_8471_1_637 e ec23643_8471_1_454 ec23643_8471_1_297 Bool.false Bool.true (ec23643_8471_1_636 e ec23643_8471_1_446 Bool.false (nat_lit 99) (ec23643_8471_1_635 e ec23643_8471_1_299 (ec23643_8471_1_96 e) ec23643_8471_1_339 ec23643_8471_1_304 (ec23643_8471_1_630 e ec23643_8471_1_170 ec23643_8471_1_299 (ec23643_8471_1_570 e) (ec23643_8471_1_680 e)) (ec23643_8471_1_693 e) (ec23643_8471_1_449 e ec_h0))) (ec23643_8471_1_636 e ec23643_8471_1_279 Bool.true (nat_lit 9929) (ec23643_8471_1_638 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_8471_1_627 e)) (ec23643_8471_1_697 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec23643_8471_1_637 e ec23643_8471_1_422 ec23643_8471_1_489 Bool.true Bool.false (ec23643_8471_1_638 e ec23643_8471_1_305 ec23643_8471_1_93 ec23643_8471_1_303 ec23643_8471_1_274 (ec23643_8471_1_633 e ec23643_8471_1_293 ec23643_8471_1_291 (nat_lit 100) (ec23643_8471_1_630 e ec23643_8471_1_39 ec23643_8471_1_293 (ec23643_8471_1_415 e) (ec23643_8471_1_694 e))) (ec23643_8471_1_634 e ec23643_8471_1_49 ec23643_8471_1_269 (nat_lit 70) (ec23643_8471_1_697 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec23643_8471_1_636 e ec23643_8471_1_473 Bool.false (nat_lit 99) (ec23643_8471_1_632 e ec23643_8471_1_283 ec23643_8471_1_299 ec23643_8471_1_365 ec23643_8471_1_353 (ec23643_8471_1_630 e ec23643_8471_1_231 ec23643_8471_1_283 (ec23643_8471_1_588 e) (ec23643_8471_1_631 e)) (ec23643_8471_1_629 e ec23643_8471_1_170 ec23643_8471_1_299 (ec23643_8471_1_570 e) (ec23643_8471_1_680 e)) ec23643_8471_1_287)))

private theorem ec23643_8471_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_506 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_494 ec23643_8471_1_506) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_494 ec23643_8471_1_506 Bool.false Bool.false (ec23643_8471_1_721 e)

private theorem ec23643_8471_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ (nat_lit 131071)) ec23643_8471_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_676 e ec23643_8471_1_461 Bool.false (nat_lit 131071) (ec23643_8471_1_723 e)

private theorem ec23643_8471_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) ec23643_8471_1_641 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add ec23643_8471_1_610 ec23643_8471_1_641) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_8471_1_637 e ec23643_8471_1_610 ec23643_8471_1_641 Bool.true Bool.false (ec23643_8471_1_724 e ec_h0)

private theorem ec23643_8471_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_8471_1_102 (ec23643_8471_1_348 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_344 ec23643_8471_1_338) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_675 e ec23643_8471_1_102 (ec23643_8471_1_348 e) ec23643_8471_1_344 ec23643_8471_1_338 (ec23643_8471_1_673 e ec23643_8471_1_49 ec23643_8471_1_320 (nat_lit 18446744073709551616) (ec23643_8471_1_670 e ec23643_8471_1_0 ec23643_8471_1_49 (ec23643_8471_1_360 e) (ec23643_8471_1_705 e))) (ec23643_8471_1_704 e)

private theorem ec23643_8471_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (Nat.add (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec23643_8471_1_367) (ec23643_8471_1_298 (nat_lit 1)))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) s → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) (ec23643_8471_1_298 (nat_lit 1)) (Nat.mul (nat_lit 2) ec23643_8471_1_367) (ec23643_8471_1_667 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700921876)) (ec23643_8471_1_706 e)) (ec23643_8471_1_673 e (ec23643_8471_1_300 e) ec23643_8471_1_367 (nat_lit 2) (ec23643_8471_1_670 e ec23643_8471_1_56 (ec23643_8471_1_300 e) (ec23643_8471_1_517 e) (ec23643_8471_1_702 e)))

private theorem ec23643_8471_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (Nat.add (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) (Nat.mul (Nat.succ (nat_lit 65535)) (Nat.add (Nat.mul (nat_lit 2) ec23643_8471_1_367) (ec23643_8471_1_298 (nat_lit 1)))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) s → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_729 e (nat_lit 65535)

private theorem ec23643_8471_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) s → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_730 e ((by decide +kernel))

private theorem ec23643_8471_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) Bool.true → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_731 e Bool.true

private theorem ec23643_8471_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_8471_1_487 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_478 e) ec23643_8471_1_86) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_405 ec23643_8471_1_493) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_675 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_8471_1_487 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_478 e) ec23643_8471_1_86) ec23643_8471_1_405 ec23643_8471_1_493 (ec23643_8471_1_673 e (ec23643_8471_1_487 e) ec23643_8471_1_400 (nat_lit 65536) (ec23643_8471_1_670 e ec23643_8471_1_245 (ec23643_8471_1_487 e) (ec23643_8471_1_654 e) (ec23643_8471_1_698 e))) (ec23643_8471_1_718 e)

private theorem ec23643_8471_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_405 ec23643_8471_1_493) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_733 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec23643_8471_1_478 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_478 e) (ec23643_8471_1_564 e)))

private theorem ec23643_8471_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_483 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_559 ec23643_8471_1_483) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_559 ec23643_8471_1_483 Bool.true Bool.true (ec23643_8471_1_734 e)

private theorem ec23643_8471_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_516 ec23643_8471_1_488) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_708 e (ec23643_8471_1_726 e)

private theorem ec23643_8471_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_650 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_576 ec23643_8471_1_650) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_576 ec23643_8471_1_650 Bool.false Bool.true (ec23643_8471_1_736 e)

private theorem ec23643_8471_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_494 ec23643_8471_1_506) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_725 e (ec23643_8471_1_716 e)

private theorem ec23643_8471_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_511 ec23643_8471_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_717 e (ec23643_8471_1_738 e)

private theorem ec23643_8471_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e)) → @LT.lt Real Real.instLT (ec23643_8471_1_530 e) ec23643_8471_1_276 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec23643_8471_1_276 (ec23643_8471_1_530 e) h

private theorem ec23643_8471_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (Nat.add ec23643_8471_1_610 ec23643_8471_1_641) (ec23643_8471_1_727 e ec_h0 (ec23643_8471_1_637 e ec23643_8471_1_553 ec23643_8471_1_573 Bool.false Bool.false (ec23643_8471_1_637 e ec23643_8471_1_451 ec23643_8471_1_432 Bool.false Bool.false (ec23643_8471_1_636 e ec23643_8471_1_436 Bool.false (nat_lit 99) (ec23643_8471_1_632 e ec23643_8471_1_78 ec23643_8471_1_283 ec23643_8471_1_281 ec23643_8471_1_366 (ec23643_8471_1_633 e ec23643_8471_1_49 ec23643_8471_1_259 (nat_lit 100) (ec23643_8471_1_630 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43200)) (ec23643_8471_1_696 e))) (ec23643_8471_1_629 e ec23643_8471_1_231 ec23643_8471_1_283 (ec23643_8471_1_588 e) (ec23643_8471_1_631 e)) ec23643_8471_1_376)) (ec23643_8471_1_636 e ec23643_8471_1_427 Bool.false (nat_lit 99) (ec23643_8471_1_632 e (ec23643_8471_1_147 e) (ec23643_8471_1_329 e) ec23643_8471_1_324 ec23643_8471_1_278 (ec23643_8471_1_633 e (ec23643_8471_1_96 e) ec23643_8471_1_301 (nat_lit 3) (ec23643_8471_1_630 e ec23643_8471_1_58 (ec23643_8471_1_96 e) (ec23643_8471_1_512 e) (ec23643_8471_1_690 e))) (ec23643_8471_1_629 e ec23643_8471_1_2 (ec23643_8471_1_329 e) ec23643_8471_1_161 (ec23643_8471_1_695 e)) (ec23643_8471_1_271 e)))) (ec23643_8471_1_637 e ec23643_8471_1_455 ec23643_8471_1_515 Bool.false Bool.false (ec23643_8471_1_636 e ec23643_8471_1_447 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_8471_1_627 e) (ec23643_8471_1_328 e) (ec23643_8471_1_150 e) ec23643_8471_1_331 ec23643_8471_1_326 (ec23643_8471_1_630 e ec23643_8471_1_119 (ec23643_8471_1_328 e) (ec23643_8471_1_531 e) (ec23643_8471_1_686 e)) (ec23643_8471_1_634 e (ec23643_8471_1_96 e) ec23643_8471_1_304 (nat_lit 2) (ec23643_8471_1_693 e)) (ec23643_8471_1_270 e))) (ec23643_8471_1_636 e ec23643_8471_1_510 Bool.false (nat_lit 99) (ec23643_8471_1_635 e (ec23643_8471_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_328 e) ec23643_8471_1_311) ec23643_8471_1_277 ec23643_8471_1_440 (ec23643_8471_1_630 e ec23643_8471_1_2 (ec23643_8471_1_329 e) ec23643_8471_1_161 (ec23643_8471_1_695 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_8471_1_627 e) (ec23643_8471_1_328 e) ec23643_8471_1_311 ec23643_8471_1_323 ec23643_8471_1_307 (ec23643_8471_1_629 e ec23643_8471_1_119 (ec23643_8471_1_328 e) (ec23643_8471_1_531 e) (ec23643_8471_1_686 e)) (ec23643_8471_1_634 e ec23643_8471_1_293 ec23643_8471_1_294 (nat_lit 1) (ec23643_8471_1_629 e ec23643_8471_1_39 ec23643_8471_1_293 (ec23643_8471_1_415 e) (ec23643_8471_1_694 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec23643_8471_1_306 e) (ec23643_8471_1_300 e) ((ec23643_8471_1_258 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_284 (ec23643_8471_1_55 e) ec23643_8471_1_288 (ec23643_8471_1_15 e ec_h0))) (ec23643_8471_1_732 e (ec23643_8471_1_671 e ec23643_8471_1_653 ec23643_8471_1_660 Bool.true Bool.true (ec23643_8471_1_671 e ec23643_8471_1_546 ec23643_8471_1_625 Bool.true Bool.false (ec23643_8471_1_671 e ec23643_8471_1_509 ec23643_8471_1_374 Bool.true Bool.true (ec23643_8471_1_676 e ec23643_8471_1_504 Bool.true (nat_lit 1) (ec23643_8471_1_713 e (ec23643_8471_1_740 e h))) (ec23643_8471_1_676 e ec23643_8471_1_340 Bool.true (nat_lit 1208925819614629173657593) (ec23643_8471_1_675 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_8471_1_668 e)) (ec23643_8471_1_707 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec23643_8471_1_739 e)) (ec23643_8471_1_737 e (ec23643_8471_1_709 e (ec23643_8471_1_735 e (ec23643_8471_1_676 e ec23643_8471_1_456 Bool.true (nat_lit 65535) (ec23643_8471_1_728 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23643_8471_1_348 e) ec23643_8471_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_8471_1_348 e) ec23643_8471_1_102) (ec23643_8471_1_364 e) ec23643_8471_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64) (ec23643_8471_1_336 e) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) (Nat.add ec23643_8471_1_290 ec23643_8471_1_200) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_348 e) (nat_lit 0) ec23643_8471_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_8471_1_441 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_441 e) (ec23643_8471_1_336 e) ec23643_8471_1_106 (ec23643_8471_1_439 e ec23643_8471_1_21 (ec23643_8471_1_336 e) ec23643_8471_1_160 (ec23643_8471_1_437 e))) (nat_lit 1279) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_441 e) ec23643_8471_1_290 ec23643_8471_1_200 Bool.true Bool.true (ec23643_8471_1_442 e (ec23643_8471_1_355 e) ec23643_8471_1_137 ec23643_8471_1_184 ec23643_8471_1_116 (ec23643_8471_1_443 e (ec23643_8471_1_336 e) ec23643_8471_1_143 (nat_lit 1280) (ec23643_8471_1_438 e ec23643_8471_1_21 (ec23643_8471_1_336 e) ec23643_8471_1_160 (ec23643_8471_1_437 e))) (ec23643_8471_1_443 e ec23643_8471_1_49 ec23643_8471_1_74 (nat_lit 23823644403) (ec23643_8471_1_438 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294582732)) (ec23643_8471_1_577 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (Nat.add ec23643_8471_1_352 ec23643_8471_1_363) (ec23643_8471_1_355 e) ec23643_8471_1_137 (Nat.mul (nat_lit 1280) ec23643_8471_1_165) ec23643_8471_1_191 (ec23643_8471_1_538 e (ec23643_8471_1_336 e) ec23643_8471_1_165 (nat_lit 1280) (ec23643_8471_1_536 e ec23643_8471_1_19 (ec23643_8471_1_336 e) ec23643_8471_1_185 (ec23643_8471_1_643 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_535 e) ec23643_8471_1_77 ec23643_8471_1_191 (ec23643_8471_1_538 e ec23643_8471_1_49 ec23643_8471_1_130 (nat_lit 23823644403) (ec23643_8471_1_536 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294587852)) (ec23643_8471_1_657 e)))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_535 e) ec23643_8471_1_352 ec23643_8471_1_363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_535 e) (ec23643_8471_1_379 e) ec23643_8471_1_137 ec23643_8471_1_247 ec23643_8471_1_187 (ec23643_8471_1_539 e (ec23643_8471_1_368 e) ec23643_8471_1_216 (nat_lit 1280) (ec23643_8471_1_534 e ec23643_8471_1_40 (ec23643_8471_1_368 e) (ec23643_8471_1_421 e) (ec23643_8471_1_533 e))) (ec23643_8471_1_539 e ec23643_8471_1_49 ec23643_8471_1_115 (nat_lit 23823644403) (ec23643_8471_1_534 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294587852)) (ec23643_8471_1_657 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (Nat.add ec23643_8471_1_384 ec23643_8471_1_525) (ec23643_8471_1_379 e) ec23643_8471_1_137 (Nat.mul (nat_lit 1280) ec23643_8471_1_264) ec23643_8471_1_230 (ec23643_8471_1_596 e (ec23643_8471_1_368 e) ec23643_8471_1_264 (nat_lit 1280) (ec23643_8471_1_593 e ec23643_8471_1_61 (ec23643_8471_1_368 e) (ec23643_8471_1_566 e) (ec23643_8471_1_589 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_592 e) ec23643_8471_1_77 ec23643_8471_1_230 (ec23643_8471_1_609 e (nat_lit 23823644403) (ec23643_8471_1_688 e))) (nat_lit 0) ((by decide +kernel)) (ec23643_8471_1_597 e ec23643_8471_1_384 ec23643_8471_1_525 Bool.true Bool.true (ec23643_8471_1_598 e ec23643_8471_1_373 Bool.true (nat_lit 1279) (ec23643_8471_1_595 e ec23643_8471_1_92 (ec23643_8471_1_335 e) ec23643_8471_1_215 ec23643_8471_1_246 (ec23643_8471_1_594 e ec23643_8471_1_49 ec23643_8471_1_186 (nat_lit 18612224) (ec23643_8471_1_590 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294602240)) (ec23643_8471_1_685 e))) (ec23643_8471_1_593 e ec23643_8471_1_41 (ec23643_8471_1_335 e) (ec23643_8471_1_518 e) (ec23643_8471_1_663 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec23643_8471_1_92 (ec23643_8471_1_306 e) (ec23643_8471_1_335 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (Nat.add ec23643_8471_1_375 ec23643_8471_1_409) ec23643_8471_1_92 (ec23643_8471_1_306 e) (Nat.mul (nat_lit 18612224) ec23643_8471_1_158) (ec23643_8471_1_89 (nat_lit 1)) (ec23643_8471_1_545 e (nat_lit 18612224) (ec23643_8471_1_656 e)) (ec23643_8471_1_526 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_8471_1_655 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_523 e) ec23643_8471_1_375 ec23643_8471_1_409 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_523 e) ec23643_8471_1_351 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_8471_1_523 e) ec23643_8471_1_98 (ec23643_8471_1_329 e) ec23643_8471_1_202 ec23643_8471_1_205 (ec23643_8471_1_528 e ec23643_8471_1_49 ec23643_8471_1_154 (nat_lit 300) (ec23643_8471_1_526 e ec23643_8471_1_7 ec23643_8471_1_49 (ec23643_8471_1_356 e) (ec23643_8471_1_640 e))) (ec23643_8471_1_521 e ec23643_8471_1_30 (ec23643_8471_1_329 e) (ec23643_8471_1_408 e) (ec23643_8471_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (Nat.add ec23643_8471_1_361 ec23643_8471_1_337) ec23643_8471_1_98 (ec23643_8471_1_329 e) (Nat.mul (nat_lit 300) ec23643_8471_1_127) (ec23643_8471_1_97 ec23643_8471_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_497 e) ec23643_8471_1_49 ec23643_8471_1_127 (nat_lit 300) (ec23643_8471_1_500 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_8471_1_652 e))) (ec23643_8471_1_499 e ec23643_8471_1_12 (ec23643_8471_1_329 e) ec23643_8471_1_166 (ec23643_8471_1_611 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_497 e) ec23643_8471_1_361 ec23643_8471_1_337 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_497 e) ec23643_8471_1_330 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_8471_1_497 e) ec23643_8471_1_78 (ec23643_8471_1_96 e) ec23643_8471_1_163 ec23643_8471_1_211 (ec23643_8471_1_508 e ec23643_8471_1_49 ec23643_8471_1_139 (nat_lit 100) (ec23643_8471_1_499 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_8471_1_652 e))) (ec23643_8471_1_500 e ec23643_8471_1_29 (ec23643_8471_1_96 e) (ec23643_8471_1_416 e) (ec23643_8471_1_503 e)) (ec23643_8471_1_648 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_497 e) (ec23643_8471_1_147 e) (ec23643_8471_1_329 e) ec23643_8471_1_242 ec23643_8471_1_198 (ec23643_8471_1_508 e (ec23643_8471_1_96 e) ec23643_8471_1_236 (nat_lit 3) (ec23643_8471_1_499 e ec23643_8471_1_29 (ec23643_8471_1_96 e) (ec23643_8471_1_416 e) (ec23643_8471_1_503 e))) (ec23643_8471_1_500 e ec23643_8471_1_12 (ec23643_8471_1_329 e) ec23643_8471_1_166 (ec23643_8471_1_611 e)) (ec23643_8471_1_271 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_8471_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_306 e) ec23643_8471_1_86) ec23643_8471_1_244 ec23643_8471_1_309 (ec23643_8471_1_528 e (ec23643_8471_1_329 e) ec23643_8471_1_206 (nat_lit 65536) (ec23643_8471_1_526 e ec23643_8471_1_30 (ec23643_8471_1_329 e) (ec23643_8471_1_408 e) (ec23643_8471_1_524 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_8471_1_523 e) (ec23643_8471_1_306 e) ec23643_8471_1_86 ec23643_8471_1_109 ec23643_8471_1_222 (ec23643_8471_1_521 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_8471_1_655 e)) (ec23643_8471_1_545 e (nat_lit 1048576) (ec23643_8471_1_656 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec23643_8471_1_306 e)).2.1 ((ec23643_8471_1_255 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_8471_1_14 e)).1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec23643_8471_1_335 e) (ec23643_8471_1_306 e) (ec23643_8471_1_318 e))))) (ec23643_8471_1_597 e ec23643_8471_1_372 ec23643_8471_1_445 Bool.true Bool.false (ec23643_8471_1_595 e (ec23643_8471_1_491 e) ec23643_8471_1_81 ec23643_8471_1_240 ec23643_8471_1_228 (ec23643_8471_1_594 e (ec23643_8471_1_487 e) ec23643_8471_1_203 (nat_lit 1280) (ec23643_8471_1_590 e ec23643_8471_1_8 (ec23643_8471_1_487 e) ec23643_8471_1_155 (ec23643_8471_1_683 e))) (ec23643_8471_1_609 e (nat_lit 2317) (ec23643_8471_1_688 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (Nat.add ec23643_8471_1_393 ec23643_8471_1_529) (ec23643_8471_1_491 e) ec23643_8471_1_81 (Nat.mul (nat_lit 1280) ec23643_8471_1_261) (Nat.mul (nat_lit 2317) ec23643_8471_1_182) (ec23643_8471_1_623 e (ec23643_8471_1_487 e) ec23643_8471_1_261 (nat_lit 1280) (ec23643_8471_1_617 e ec23643_8471_1_68 (ec23643_8471_1_487 e) (ec23643_8471_1_568 e) (ec23643_8471_1_615 e))) (ec23643_8471_1_622 e ec23643_8471_1_49 ec23643_8471_1_182 (nat_lit 2317) (ec23643_8471_1_618 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 246280)) (ec23643_8471_1_689 e))) (nat_lit 9) ((by decide +kernel)) (ec23643_8471_1_620 e ec23643_8471_1_393 ec23643_8471_1_529 Bool.true Bool.true (ec23643_8471_1_624 e ec23643_8471_1_381 Bool.true (nat_lit 1279) (ec23643_8471_1_621 e ec23643_8471_1_129 ec23643_8471_1_46 ec23643_8471_1_224 ec23643_8471_1_265 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_616 e) ec23643_8471_1_83 ec23643_8471_1_224 (ec23643_8471_1_639 e (nat_lit 7) (ec23643_8471_1_691 e))) (ec23643_8471_1_623 e ec23643_8471_1_23 ec23643_8471_1_239 (nat_lit 10) (ec23643_8471_1_617 e ec23643_8471_1_32 ec23643_8471_1_23 (ec23643_8471_1_562 e) (ec23643_8471_1_679 e))) (ec23643_8471_1_135 ec23643_8471_1_378 (Nat.add ec23643_8471_1_343 ec23643_8471_1_357) ec23643_8471_1_129 ec23643_8471_1_46 ec23643_8471_1_195 ec23643_8471_1_217 (ec23643_8471_1_419 ec23643_8471_1_49 ec23643_8471_1_142 (nat_lit 7) (ec23643_8471_1_412 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_608)) (ec23643_8471_1_419 ec23643_8471_1_23 ec23643_8471_1_199 (nat_lit 10) (ec23643_8471_1_412 ec23643_8471_1_16 ec23643_8471_1_23 ec23643_8471_1_190 ec23643_8471_1_565)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec23643_8471_1_411 ec23643_8471_1_343 ec23643_8471_1_357 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_8471_1_411 ec23643_8471_1_53 ec23643_8471_1_83 ec23643_8471_1_243 ec23643_8471_1_171 (ec23643_8471_1_419 ec23643_8471_1_24 ec23643_8471_1_218 (nat_lit 10) (ec23643_8471_1_412 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_285 ec23643_8471_1_410)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_8471_1_411 ec23643_8471_1_49 ec23643_8471_1_131 (nat_lit 7) (ec23643_8471_1_413 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_608)) (ec23643_8471_1_135 ec23643_8471_1_433 (Nat.add ec23643_8471_1_333 ec23643_8471_1_358) ec23643_8471_1_53 ec23643_8471_1_83 (Nat.mul (nat_lit 10) ec23643_8471_1_225) ec23643_8471_1_195 (ec23643_8471_1_481 ec23643_8471_1_24 ec23643_8471_1_225 (nat_lit 10) (ec23643_8471_1_467 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_401 ec23643_8471_1_463)) (ec23643_8471_1_479 ec23643_8471_1_49 ec23643_8471_1_142 (nat_lit 7) (ec23643_8471_1_474 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_646)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec23643_8471_1_466 ec23643_8471_1_333 ec23643_8471_1_358 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_8471_1_466 ec23643_8471_1_302 ec23643_8471_1_83 ec23643_8471_1_217 ec23643_8471_1_171 (ec23643_8471_1_479 ec23643_8471_1_293 ec23643_8471_1_199 (nat_lit 10) (ec23643_8471_1_474 ec23643_8471_1_16 ec23643_8471_1_293 ec23643_8471_1_190 ec23643_8471_1_599)) (ec23643_8471_1_481 ec23643_8471_1_49 ec23643_8471_1_131 (nat_lit 7) (ec23643_8471_1_467 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_646)) ec23643_8471_1_687) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec23643_8471_1_466 ec23643_8471_1_321 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec23643_8471_1_466 ec23643_8471_1_24 ec23643_8471_1_293 ec23643_8471_1_218 ec23643_8471_1_196 (ec23643_8471_1_474 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_401 ec23643_8471_1_463) (ec23643_8471_1_467 ec23643_8471_1_16 ec23643_8471_1_293 ec23643_8471_1_190 ec23643_8471_1_599) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec23643_8471_1_411 ec23643_8471_1_332 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec23643_8471_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_8471_1_24) ec23643_8471_1_23 ec23643_8471_1_225 ec23643_8471_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec23643_8471_1_411 ec23643_8471_1_24 ec23643_8471_1_225 (ec23643_8471_1_413 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_285 ec23643_8471_1_410)) (ec23643_8471_1_413 ec23643_8471_1_16 ec23643_8471_1_23 ec23643_8471_1_190 ec23643_8471_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)))))))) (ec23643_8471_1_620 e ec23643_8471_1_386 ec23643_8471_1_444 Bool.true Bool.false (ec23643_8471_1_624 e ec23643_8471_1_369 Bool.true (nat_lit 9) (ec23643_8471_1_621 e (ec23643_8471_1_543 e) ec23643_8471_1_80 ec23643_8471_1_250 ec23643_8471_1_214 (ec23643_8471_1_622 e (ec23643_8471_1_541 e) ec23643_8471_1_207 (nat_lit 1280) (ec23643_8471_1_618 e ec23643_8471_1_5 (ec23643_8471_1_541 e) ec23643_8471_1_172 (ec23643_8471_1_684 e))) (ec23643_8471_1_639 e (nat_lit 1421) (ec23643_8471_1_691 e)) (ec23643_8471_1_144 (ec23643_8471_1_575 e) ec23643_8471_1_458 (ec23643_8471_1_543 e) ec23643_8471_1_80 ec23643_8471_1_212 ec23643_8471_1_181 (ec23643_8471_1_583 e (ec23643_8471_1_541 e) ec23643_8471_1_183 (nat_lit 1280) (ec23643_8471_1_578 e ec23643_8471_1_11 (ec23643_8471_1_541 e) ec23643_8471_1_169 (ec23643_8471_1_659 e))) (ec23643_8471_1_585 e ec23643_8471_1_49 ec23643_8471_1_104 (nat_lit 1421) (ec23643_8471_1_579 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) (ec23643_8471_1_681 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_582 e) ec23643_8471_1_347 ec23643_8471_1_362 Bool.true Bool.true (ec23643_8471_1_584 e ec23643_8471_1_312 ec23643_8471_1_80 ec23643_8471_1_238 ec23643_8471_1_175 (ec23643_8471_1_585 e ec23643_8471_1_292 ec23643_8471_1_220 (nat_lit 1280) (ec23643_8471_1_579 e ec23643_8471_1_34 ec23643_8471_1_292 (ec23643_8471_1_563 e) (ec23643_8471_1_581 e))) (ec23643_8471_1_583 e ec23643_8471_1_49 ec23643_8471_1_111 (nat_lit 1421) (ec23643_8471_1_578 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) (ec23643_8471_1_681 e))) (ec23643_8471_1_144 ec23643_8471_1_434 ec23643_8471_1_458 ec23643_8471_1_312 ec23643_8471_1_80 ec23643_8471_1_212 ec23643_8471_1_181 (ec23643_8471_1_486 ec23643_8471_1_292 ec23643_8471_1_183 (nat_lit 1280) (ec23643_8471_1_477 ec23643_8471_1_11 ec23643_8471_1_292 ec23643_8471_1_169 ec23643_8471_1_601)) (ec23643_8471_1_484 ec23643_8471_1_49 ec23643_8471_1_104 (nat_lit 1421) (ec23643_8471_1_472 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) ec23643_8471_1_644)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec23643_8471_1_465 ec23643_8471_1_347 ec23643_8471_1_362 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_8471_1_465 ec23643_8471_1_51 ec23643_8471_1_80 ec23643_8471_1_238 ec23643_8471_1_175 (ec23643_8471_1_484 ec23643_8471_1_22 ec23643_8471_1_220 (nat_lit 1280) (ec23643_8471_1_472 ec23643_8471_1_34 ec23643_8471_1_22 ec23643_8471_1_399 ec23643_8471_1_464)) (ec23643_8471_1_486 ec23643_8471_1_49 ec23643_8471_1_111 (nat_lit 1421) (ec23643_8471_1_477 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) ec23643_8471_1_644)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (Nat.add ec23643_8471_1_359 ec23643_8471_1_385) ec23643_8471_1_51 ec23643_8471_1_80 (Nat.mul (nat_lit 1280) ec23643_8471_1_210) (Nat.mul (nat_lit 1421) ec23643_8471_1_145) (ec23643_8471_1_482 ec23643_8471_1_22 ec23643_8471_1_210 (nat_lit 1280) (ec23643_8471_1_471 ec23643_8471_1_37 ec23643_8471_1_22 ec23643_8471_1_403 ec23643_8471_1_469)) (ec23643_8471_1_485 ec23643_8471_1_49 ec23643_8471_1_145 (nat_lit 1421) (ec23643_8471_1_468 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37848)) ec23643_8471_1_645)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec23643_8471_1_475 ec23643_8471_1_359 ec23643_8471_1_385 Bool.true Bool.false (ec23643_8471_1_480 ec23643_8471_1_319 Bool.true (nat_lit 405) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_8471_1_475 ec23643_8471_1_302 ec23643_8471_1_83 ec23643_8471_1_234 ec23643_8471_1_174 (ec23643_8471_1_485 ec23643_8471_1_293 ec23643_8471_1_197 (nat_lit 10) (ec23643_8471_1_468 ec23643_8471_1_17 ec23643_8471_1_293 ec23643_8471_1_192 ec23643_8471_1_600)) (ec23643_8471_1_482 ec23643_8471_1_49 ec23643_8471_1_117 (nat_lit 7) (ec23643_8471_1_471 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37848)) ec23643_8471_1_645)) ec23643_8471_1_687)) (ec23643_8471_1_480 ec23643_8471_1_370 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_8471_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_8471_1_293) ec23643_8471_1_252 ec23643_8471_1_213 (ec23643_8471_1_485 ec23643_8471_1_22 ec23643_8471_1_208 (nat_lit 256) (ec23643_8471_1_468 ec23643_8471_1_37 ec23643_8471_1_22 ec23643_8471_1_403 ec23643_8471_1_469)) (ec23643_8471_1_482 ec23643_8471_1_293 ec23643_8471_1_164 (nat_lit 406) (ec23643_8471_1_471 ec23643_8471_1_17 ec23643_8471_1_293 ec23643_8471_1_192 ec23643_8471_1_600)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec23643_8471_1_465 ec23643_8471_1_325 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec23643_8471_1_465 ec23643_8471_1_292 ec23643_8471_1_22 ec23643_8471_1_179 ec23643_8471_1_221 (ec23643_8471_1_472 ec23643_8471_1_11 ec23643_8471_1_292 ec23643_8471_1_169 ec23643_8471_1_601) (ec23643_8471_1_477 ec23643_8471_1_34 ec23643_8471_1_22 ec23643_8471_1_399 ec23643_8471_1_464) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec23643_8471_1_276 Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_582 e) ec23643_8471_1_325 Bool.true (nat_lit 1279) (ec23643_8471_1_584 e (ec23643_8471_1_541 e) ec23643_8471_1_292 ec23643_8471_1_179 ec23643_8471_1_221 (ec23643_8471_1_579 e ec23643_8471_1_11 (ec23643_8471_1_541 e) ec23643_8471_1_169 (ec23643_8471_1_659 e)) (ec23643_8471_1_578 e ec23643_8471_1_34 ec23643_8471_1_292 (ec23643_8471_1_563 e) (ec23643_8471_1_581 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec23643_8471_1_537 e) ec23643_8471_1_276 (ec23643_8471_1_740 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) (Nat.add ec23643_8471_1_180 ec23643_8471_1_282) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_537 e) (nat_lit 0) (ec23643_8471_1_47 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_8471_1_602 e)) (ec23643_8471_1_606 e (nat_lit 1) (ec23643_8471_1_537 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_8471_1_664 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_8471_1_602 e) ec23643_8471_1_180 ec23643_8471_1_282 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_8471_1_602 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_478 e) (nat_lit 0) ec23643_8471_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_8471_1_602 e)) (ec23643_8471_1_605 e ec23643_8471_1_18 (ec23643_8471_1_478 e) (ec23643_8471_1_544 e) (ec23643_8471_1_603 e)) (ec23643_8471_1_564 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_602 e) (ec23643_8471_1_478 e) (ec23643_8471_1_540 e) ec23643_8471_1_125 ec23643_8471_1_118 (ec23643_8471_1_606 e ec23643_8471_1_18 (ec23643_8471_1_478 e) (ec23643_8471_1_544 e) (ec23643_8471_1_603 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_8471_1_602 e) (ec23643_8471_1_537 e) ec23643_8471_1_65 (nat_lit 2) (ec23643_8471_1_605 e (nat_lit 1) (ec23643_8471_1_537 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_8471_1_664 e))) (ec23643_8471_1_647 e))))))))))) (ec23643_8471_1_624 e ec23643_8471_1_431 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_487 e) ec23643_8471_1_23) (ec23643_8471_1_541 e) ec23643_8471_1_391 ec23643_8471_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23643_8471_1_616 e) (ec23643_8471_1_487 e) ec23643_8471_1_23 ec23643_8471_1_267 ec23643_8471_1_237 (ec23643_8471_1_618 e ec23643_8471_1_68 (ec23643_8471_1_487 e) (ec23643_8471_1_568 e) (ec23643_8471_1_615 e)) (ec23643_8471_1_618 e ec23643_8471_1_32 ec23643_8471_1_23 (ec23643_8471_1_562 e) (ec23643_8471_1_679 e))) (ec23643_8471_1_617 e ec23643_8471_1_5 (ec23643_8471_1_541 e) ec23643_8471_1_172 (ec23643_8471_1_684 e)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_8471_1_537 e) (ec23643_8471_1_478 e) Bool.false (nat_lit 1) (nat_lit 2) (ec23643_8471_1_567 e) ((by decide +kernel))).1 (ec23643_8471_1_564 e)))))))) (ec23643_8471_1_598 e ec23643_8471_1_430 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_592 e) (ec23643_8471_1_460 e) (ec23643_8471_1_487 e) ec23643_8471_1_392 ec23643_8471_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23643_8471_1_592 e) (ec23643_8471_1_335 e) (ec23643_8471_1_368 e) ec23643_8471_1_249 ec23643_8471_1_262 (ec23643_8471_1_590 e ec23643_8471_1_41 (ec23643_8471_1_335 e) (ec23643_8471_1_518 e) (ec23643_8471_1_663 e)) (ec23643_8471_1_590 e ec23643_8471_1_61 (ec23643_8471_1_368 e) (ec23643_8471_1_566 e) (ec23643_8471_1_589 e))) (ec23643_8471_1_593 e ec23643_8471_1_8 (ec23643_8471_1_487 e) ec23643_8471_1_155 (ec23643_8471_1_683 e)) (ec23643_8471_1_607 e))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_535 e) ec23643_8471_1_322 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_8471_1_535 e) (ec23643_8471_1_336 e) (ec23643_8471_1_368 e) ec23643_8471_1_188 ec23643_8471_1_201 (ec23643_8471_1_534 e ec23643_8471_1_19 (ec23643_8471_1_336 e) ec23643_8471_1_185 (ec23643_8471_1_643 e)) (ec23643_8471_1_536 e ec23643_8471_1_40 (ec23643_8471_1_368 e) (ec23643_8471_1_421 e) (ec23643_8471_1_533 e)) (ec23643_8471_1_354 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_8471_1_441 e) ec23643_8471_1_133 Bool.true (nat_lit 23823644402) (ec23643_8471_1_442 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_8471_1_441 e)) (ec23643_8471_1_439 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294582732)) (ec23643_8471_1_577 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))) (ec23643_8471_1_715 e ec_h0)))))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma paid_oai (hw : w.Valid) (hz : z.Valid) (ht : 0 ≤ t) (ht' : t + e.tick ≤ 1)
    (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    (h : Often e.mass fun a =>
      LocalStep G w z (t + e.tick) (r + 4*e.chip) (κ.comp a.toRingHom)) :
    LostAll G w z t r := by
  obtain ⟨d,ld,md,bd,hd⟩ := apt_weights hw hz
  have nd (v : Emb qbar) := (v.arch_nonneg zero_le_one).trans (bd v)
  have hp : 0 ≤ e.stepPrec w.H/4 := by linarith only [prec_nonneg hw]
  obtain ⟨k,lk,mk,nk,hk⟩ := h.alloc p κ hp
  have bm : mean qbar d ≤ exp ((e.s:ℝ)^3) * e.mass / 2 :=
    md.trans (by 
                   exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e)) (ec23643_8471_1_741 e ec_h0))))
  obtain ⟨j,lj,mj,nj,hj⟩ := thin lk mk nk hk ld nd bm hp (Real.exp_pos _)
  intro K _ _ σ u y ctl
  rw [Down, ← family_pack, ← eval_family]
  refine G.toGame.step_poly _ _ j ht (le_add_of_nonneg_right e.tick_nonneg) ht'
    (ld.const_mul ((e.s:ℝ)^2 * w.H)) lj ?_ nj ?_ ?_ ?_ σ _
  · exact fun v => mul_nonneg (mul_nonneg (sq_nonneg _)
      (e.quota_pos.le.trans (charge_floor hw))) (nd v)
  · rw [mean_const_mul, add_sub_cancel_left]
    exact pay hw md mj
  · intro v x hx
    rw [eval_family]
    exact formatted_small (family_height hw (bd v) (hd v) hx)
  · intro v hv x hx
    obtain ⟨hb,he,a,ha,hv⟩ := hj v hv
    have hs : LocalStep G w z (t+e.tick) (r+4*e.chip) v.cHom := by
      subst v
      rw [cHom_galois]
      exact ha
    rw [he,eval_family]
    exact (close_family hw hb (hd v) hs hx).surface

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.paid_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.paid_oai
