-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.cheapDeterminant_s843
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T23:55:03.774272+00:00
-- url     : https://prove2.me/submissions/c860022e-8406-42ac-94f7-5304fe5a9e4f

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block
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
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_87.hex_0e.Def_OAIQ843VT002
import Definitions.hex_a5.hex_57.Def_OAIQ843VT004

section
-- module Solutions.OAIQ843VT.ABC_Homogeneous
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Additional API for weighted homogeneous polynomials. -/

section

namespace OAI.NumberTheory.ABC.Homogeneous

open MvPolynomial

variable {R S M σ τ : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w : σ → M} {v : τ → M} {m : M} {f : MvPolynomial σ R}

lemma aeval [Algebra R S] (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ S}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C, MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul, aeval_X]; exact hp.mul (hg i)

end OAI.NumberTheory.ABC.Homogeneous
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_HeightFiltration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height filtration for ordinary arcs

Ordinary arcs and a harmonic-series determinant bound provide an elementary
replacement of the cotangent positivity input in [L]. Here we prove the key
filtration estimate (`vector`) for one arc test.

## Ordinary boundedness

Each fixed polynomial (after multiplication by a nonzero scalar) becomes integral
in local variables after allowing some power of `h`, uniform at all valuations.
This follows from the generators condition.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial

variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)

lemma mem_lattice {v : V} {p} :
    p ∈ T.lattice v ↔ ∀ d, (aeval (T.images v) p).coeff d ∈ O v := by
  change aeval (T.images v) p ∈ Set.range (MvPolynomial.map (O v).subtype) ↔ _
  generalize (aeval (T.images v)) p = q
  constructor
  · rintro ⟨q, rfl⟩ d
    rw [coeff_map]
    exact Subtype.property _
  · intro H
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, H d⟩, rfl⟩

variable (B : Budget O h)

lemma coords_mem (i : T.ι) (n : ℕ) (hn : n ≤ N) (v : V) :
    C (h v ^ 1) * T.coords i n ∈ T.lattice v := by
  simpa only [mem_lattice, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, pow_one]
    using T.coords_cost i n hn v

include B in
lemma bounded (p : Poly N r F) : T.Bounded p := by
  change p ∈ T.boundedAlgebra B
  induction p using MvPolynomial.induction_on with
  | C c => exact T.bounded_c B c
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha =>
    refine mul_mem ha (T.generates (T.boundedAlgebra B) (fun j n hn => ?_) i)
    refine ⟨1, 1, one_ne_zero, fun v => ?_⟩
    rw [mul_one]
    exact ⟨pow_mem (B.integral v) _, T.coords_mem _ _ hn v⟩

/-!
## Cutting the arc cone

On each graded component we must find just **one** positive-weight function, not
identically zero, of low cost per unit weight. High arc coefficients qualify. If
they all vanish on the component, take a common geometric root of the boundary
coordinates. Positive powers of the reciprocal of the root are integral everywhere.
Project and clear denominators, then use the root recurrence to see we get elements of
unbounded weights at bounded cost.

"Integral" here means for the local structures obtained by our substitutions (or their
images in the quotient); the informal claim about the powers is made precise directly by
the projection argument and doesn't need a notion of extended local structure on field
extensions or normalizations. Importantly, the root argument works for a root which is a
basepoint (all coordinates vanish), too.
-/

lemma arc_hom {E : Type} [Field E] [IsAlgClosed E] (f : Poly N r F →+* E)
    (a : Fin N × Fin r) (ha : f (X a) ≠ 0)
    (high : ∀ i n, n ≤ N → N < D * n → f (T.coords i n) = 0) :
    ∃ t : E, ∀ i ∈ T.boundary, ∑ n ∈ Finset.range (N+1), f (T.coords i n) * t ^ n = 0 := by
  let := (f.comp C).toAlgebra
  let g : Poly N r F →ₐ[F] E := {f with commutes' := fun _ => rfl}
  have nx : g ∘ X ≠ 0 := fun e => ha (congrFun e a)
  have H := T.arc E _ nx
  rw [← aeval_unique g] at H
  exact H high

attribute [local instance] MvPolynomial.weightedGradedAlgebra

local notation "R" => Poly N r F
local notation "H" => weightedHomogeneousSubmodule F (wt (N := N) (r := r))
local notation "pr" => weightedHomogeneousComponent wt

lemma component_mul {i : ℕ} {p : R} (hp : p ∈ H i) (q : R) (n : ℕ) :
    pr n (p * q) = p * (if i ≤ n then pr (n-i) q else 0) := by
  rw [mul_ite, mul_zero]
  simp only [← weightedDecomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem H n hp

lemma lattice_component {v : V} {p} (hp : p ∈ T.lattice v) (n : ℕ) :
    pr n p ∈ T.lattice v := by
  have comm (q : R) : aeval (T.images v) (pr n q) = pr n (aeval (T.images v) q) := by
    let g : H →+*ᵍ H := ⟨(aeval (T.images v)).toRingHom,
      fun h => OAI.NumberTheory.ABC.Homogeneous.aeval h (T.images_hom v)⟩
    simp only [← weightedDecomposition.decompose'_apply]
    exact g.map_directSumDecompose H H
  rw [T.mem_lattice] at *
  intro d
  rw [comm, coeff_weightedHomogeneousComponent]
  split_ifs
  · exact hp d
  · exact zero_mem _

private lemma projected_powers {K L : Type} [Field K] [Field L] [Algebra K L]
    {u : L} (hu : IsAlgebraic K u) (nu : u ≠ 0) :
    ∃ π : L →ₗ[K] K, ∀ b : ℕ, ∃ m ≥ b, π (u^m) ≠ 0 := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine ⟨π, fun b => ?_⟩
  by_contra! z
  have mem : (u^b)⁻¹ ∈ Algebra.adjoin K {u} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu]
    exact show (u^b)⁻¹ ∈ IntermediateField.adjoin K {u}
      from inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self K u) _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
  obtain ⟨p, hp⟩ := mem
  have vanish (q : Polynomial K) : π (Polynomial.aeval u q * u^b) = 0 := by
    induction q using Polynomial.induction_on' with
    | add _ _ ih jh => rw [map_add, add_mul, map_add, ih, jh, zero_add]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, mul_assoc, ← pow_add, ← Algebra.smul_def, map_smul,
        z _ (Nat.le_add_left ..), smul_zero]
  specialize vanish p
  have e : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  change Polynomial.aeval u p = _ at hp
  rw [hp, inv_mul_cancel₀ (pow_ne_zero _ nu), e] at vanish
  exact one_ne_zero vanish

private lemma root_data {K : Type} [Field K]
    (f : R →+* K) (a : Fin N × Fin r) (ha : f (X a) ≠ 0) (v₀ : V)
    (high : ∀ i n, n ≤ N → N < D * n → f (T.coords i n) = 0) :
    ∃ t : AlgebraicClosure K, t ≠ 0 ∧ ∀ v : V,
      ∃ p : ℕ → R, (∀ i < N, p i ∈ H (i+1) ∧ p i ∈ T.lattice v) ∧
        ∑ i ∈ Finset.range N, algebraMap K (AlgebraicClosure K) (f (p i)) * t^(i+1) = 1 := by
  let g := (algebraMap K (AlgebraicClosure K)).comp f
  obtain ⟨t, ht⟩ := T.arc_hom g a ((map_ne_zero (algebraMap K _)).mpr ha)
    (fun i n hn pn => by simp [g, high i n hn pn])
  refine ⟨t, ?_, ?_⟩
  · rintro rfl
    obtain ⟨i, hi, b, hb, eq, -⟩ := T.coords_local v₀
    have e := ht i hi
    rw [Finset.sum_range_succ', pow_zero, mul_one, eq,
      Finset.sum_eq_zero (by simp), zero_add] at e
    exact (map_ne_zero (g.comp C)).mpr hb e
  intro v
  obtain ⟨i, hi, b, hb, eq, L⟩ := T.coords_local v
  refine ⟨fun j => -(C b⁻¹ * T.coords i (j+1)), fun j hj => ⟨?_, ?_⟩, ?_⟩
  · exact ((T.coords_hom i _ hj).C_mul _).neg
  · apply neg_mem
    rw [T.mem_lattice, map_mul, aeval_C]
    change ∀ _, (C _ * _).coeff _ ∈ _
    intro d
    rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    exact L _ hj d
  change (∑ j ∈ _, g _ * _) = _
  specialize ht i hi
  rw [Finset.sum_range_succ', eq, pow_zero, mul_one] at ht
  simp only [map_neg, map_mul, neg_mul, mul_assoc, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left ht, mul_neg, neg_neg, ← map_mul, ← map_mul,
    inv_mul_cancel₀ hb, map_one, map_one]

private lemma power_rec {K L : Type} [Field K] [Field L] [Algebra K L]
    (π : L →ₗ[K] K) {t : L} (ht : t ≠ 0) (u : ℕ → K)
    (hu : ∑ i ∈ Finset.range N, algebraMap K L (u i) * t^(i+1) = 1)
    {m : ℕ} (hm : N ≤ m) :
    π (t⁻¹ ^ m) = ∑ i ∈ Finset.range N, u i * π (t⁻¹ ^ (m-(i+1))) := by
  calc
    _ = π (1 * t⁻¹ ^ m) := by rw [one_mul]
    _ = _ := by
      rw [← hu, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
      congr 2
      have hi' : i+1 ≤ m := (Finset.mem_range.mp hi).trans_le hm
      exact (calc
        _ = t^(i+1) * t⁻¹ ^ ((i+1)+(m-(i+1))) := by rw [Nat.add_sub_cancel' hi']
        _ = _ := by rw [pow_add t⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul])

private lemma propagate {K : Type} [Field K] (f : R →+* K) (a : ℕ → K)
    (v : V) (w : R)
    (p : ℕ → R) (hp : ∀ i < N, p i ∈ H (i+1) ∧ p i ∈ T.lattice v)
    (recurr : ∀ m ≥ N, a m = ∑ i ∈ Finset.range N, f (p i) * a (m-(i+1)))
    (seed : ∀ m < N, ∃ q, f q = a m ∧ w*q ∈ T.lattice v)
    (m : ℕ) :
    ∃ q, f q = a m ∧ w*q ∈ T.lattice v ∧ ∀ n, n+N ≤ m → pr n q = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m N with hm | hm
    · obtain ⟨q, hq, hq'⟩ := seed m hm
      exact ⟨q, hq, hq', fun _ h => by omega⟩
    choose! q hq using ih
    refine ⟨∑ i ∈ Finset.range N, p i * q (m-(i+1)), ?_, ?_, ?_⟩
    · rw [map_sum, recurr m hm]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [map_mul, (hq _ (by simp at hi; omega)).1]
    · rw [Finset.mul_sum]
      refine sum_mem (fun i hi => ?_)
      rw [mul_left_comm]
      exact mul_mem (hp i (Finset.mem_range.mp hi)).2
        (hq _ (by simp at hi; omega)).2.1
    · intro n hn
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi := Finset.mem_range.mp hi
      rw [component_mul (hp i hi).1]
      split
      · rw [(hq _ (by omega)).2.2 _ (by omega), mul_zero]
      · exact mul_zero _

lemma c_mul_notMem {I : Ideal R} {p : R} {c : F}
    (hc : c ≠ 0) (hp : p ∉ I) : C c * p ∉ I := by
  intro hc'
  have t := I.mul_mem_left (C c⁻¹) hc'
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at t
  exact hp t

lemma c_mul_hom {p : R} {n : ℕ} (hp : p ∈ H n) (c : F) : C c * p ∈ H n :=
  IsWeightedHomogeneous.C_mul hp c

include B in
lemma cut [Nonempty V] (I : Ideal R) (hom : I.IsHomogeneous H)
    (prime : I.IsPrime) (a : Fin N × Fin r) (ha : X a ∉ I) :
    ∃ (n e : ℕ) (p : R), 0 < n ∧ N * e ≤ (D+1) * n ∧ p ∈ H n ∧ p ∉ I ∧
      ∀ v, ∃ q ∈ H n, q-p ∈ I ∧ C (h v ^ e) * q ∈ T.lattice v := by
  classical
  by_cases hi : ∃ i n, n ≤ N ∧ N < D*n ∧ T.coords i n ∉ I
  · obtain ⟨i, n, hn, hn', hn''⟩ := hi
    have m := T.coords_hom i n hn
    refine ⟨n, 1, _, Nat.pos_of_ne_zero ?_, by rw [add_mul]; omega, m, hn'',
      fun v => ⟨_, m, by rw [sub_self]; exact zero_mem _, T.coords_mem _ _ hn v⟩⟩
    rintro rfl; simp at hn'
  push Not at hi
  let v₀ : V := Classical.ofNonempty
  let K := FractionRing (R ⧸ I)
  let f := (algebraMap _ K).comp (Ideal.Quotient.mk I)
  have ker (p : R) : f p = 0 ↔ p ∈ I := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ K),
      Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨t, nt, pv⟩ := T.root_data f a (by exact fun h => ha ((ker _).mp h)) v₀
    (fun i n h h' => (ker _).mpr (hi i n h h'))
  obtain ⟨π, hπ⟩ := projected_powers (Algebra.IsAlgebraic.isAlgebraic («R» := K) t⁻¹)
    (inv_ne_zero nt)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (R ⧸ I)) (fun m : Fin N => π (t⁻¹ ^ m.val))

  let z := algebraMap _ K b.val
  have nz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr
    (nonZeroDivisors.ne_zero b.property)
  let u (m : ℕ) := π (t⁻¹ ^ m) * z
  have seed (m : Fin N) : ∃ q, f q = u m := by
    obtain ⟨q, hq⟩ := hb m
    rw [Algebra.smul_def, mul_comm] at hq
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨q, hq⟩
  choose seedPoly hseed using seed
  obtain ⟨e, c, nc, hc⟩ := T.uniformlyBounded (Finset.univ.image seedPoly)
    (fun p _ => T.bounded B p)
  obtain ⟨m, bm, hm⟩ := hπ (N*e+N)
  have loc (v : V) : ∃ q, f q = u m ∧ C (h v ^ e * c) * q ∈ T.lattice v ∧
      ∀ n, n + N ≤ m → pr n q = 0 := by
    obtain ⟨p, hp, hp'⟩ := pv v
    refine T.propagate f u v _ p hp ?_ ?_ m
    · intro j hj
      dsimp only [u]
      rw [power_rec π nt _ hp' hj, Finset.sum_mul]
      simp only [mul_assoc]
    · intro j hj
      exact ⟨_, hseed ⟨j, hj⟩, (hc v).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

  obtain ⟨p, hp, -, low⟩ := loc v₀
  have nn : p ∉ I := by
    rw [← ker, hp]; exact mul_ne_zero hm nz
  rw [mem_iff_weightedHomogeneousComponent_mem _ _ hom] at nn
  obtain ⟨n, hn⟩ := not_forall.mp nn
  have bn : N*e < n := by
    by_contra! h
    exact hn ((low n (by omega)).symm ▸ zero_mem I)
  refine ⟨n, e, C c * pr n p, by omega, by rw [add_mul, one_mul]; omega,
    c_mul_hom (weightedHomogeneousComponent_mem ..) c, c_mul_notMem nc hn, fun v => ?_⟩
  obtain ⟨q, hq, L, -⟩ := loc v
  refine ⟨C c * pr n q, c_mul_hom (weightedHomogeneousComponent_mem ..) c, ?_, ?_⟩
  · rw [← mul_sub, ← map_sub]
    apply I.mul_mem_left
    apply weightedHomogeneousComponent_mem_of_mem _ _ hom
    rw [← ker, map_sub, hq, hp, sub_self]
  · rw [← mul_assoc, ← map_mul, ← weightedHomogeneousComponent_C_mul]
    exact T.lattice_component L _

/-!
## Height filtration for ordinary arcs

The graded Noetherian step. Given any proper subspace of weight `n`, find a new
vector with a representative, modulo the subspace, integral in local variables
at cost `O(n/N) + O_N(1)` powers of `h`. Indeed, the same holds for a subspace
containing the weight-`n` part of a specified homogeneous ideal I — with proof by
descending induction on I. When I is prime cut using the cheap p from the previous
section; multiplication by p can be iterated at low cost per weight.
-/

local notation "G" => D+1

private lemma step (I J : Ideal R) (hom : I.IsHomogeneous H) {p : R} {m : ℕ}
    (hp : p ∈ H m) (e : ℕ)
    (L : ∀ v, ∃ q ∈ H m, q-p ∈ I ∧ C (h v ^ e) * q ∈ T.lattice v)
    (ann : ∀ x ∈ J, p*x ∈ I) (n : ℕ) (b b₁ b₂ : ℕ)
    (hyp₁ : T.Enough (I ⊔ Ideal.span {p}) n b₁)
    (hyp₂ : ∀ k, n = m + k → T.Enough J k b₂)
    (hb₁ : b₁ ≤ b) (hb₂ : N*e + b₂ ≤ (G)*m + b) :
    T.Enough I n b := by
  intro U hU hn
  by_cases h : ∀ x ∈ H n, x ∈ I ⊔ Ideal.span {p} → x ∈ U
  · obtain ⟨x, g, nx, a, ha, Lx⟩ := hyp₁ U h hn
    exact ⟨x, g, nx, a, by omega, Lx⟩
  push Not at h
  obtain ⟨x, hx, hx', nx⟩ := h
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
  let k := n-m
  have ny := hU _ (weightedHomogeneousComponent_mem ..)
    (weightedHomogeneousComponent_mem_of_mem _ _ hom hy n)
  have nw : pr n (p*w) ∉ U := by
    intro hw
    have g := U.add_mem ny hw
    rw [← map_add, h, weightedHomogeneousComponent_eq_self hx] at g
    exact nx g

  rw [component_mul hp] at nw
  split at nw
  case isFalse => simp at nw
  have nk : n = m+k := by dsimp [k]; omega
  let W := U.comap (LinearMap.mulLeft F p)
  have gr {a b : R} (ha : a ∈ H m) (hb : b ∈ H k) : a*b ∈ H n :=
    nk.symm ▸ SetLike.mul_mem_graded ha hb
  obtain ⟨s, gs, ns, d, hd, Ls⟩ := hyp₂ k nk W
    (fun t gt ht => hU _ (gr hp gt) (ann t ht))
    (fun le => nw (le (show pr k w ∈ H k from weightedHomogeneousComponent_mem ..)))
  refine ⟨p*s, gr hp gs, ns, e+d, ?_, fun v => ?_⟩
  · conv_rhs => rw [nk, mul_add]
    rw [mul_add]; omega
  obtain ⟨p', gp', hp', lp'⟩ := L v
  obtain ⟨s', gs', hs', ls'⟩ := Ls v
  refine ⟨p'*s', gr gp' gs', ?_, ?_⟩
  · have z := U.add_mem
      (hU _ (gr (sub_mem gp' hp) gs') (I.mul_mem_right _ hp'))
      (show p*(s'-s) ∈ U from hs')
    rw [sub_mul, mul_sub, sub_add_sub_cancel] at z
    exact z
  · rw [pow_add, map_mul, mul_mul_mul_comm]
    exact mul_mem lp' ls'

private lemma base (I : Ideal R) (hx : ∀ a, X a ∈ I) (n : ℕ) :
    T.Enough I n 0 := by
  intro U hU hn
  have pos (m : ℕ) (p : R) (hp : IsWeightedHomogeneous wt p m) : m ≠ 0 → p ∈ I := by
    induction hp using OAI.NumberTheory.ABC.Homogeneous.induction_on_C_add_X with
    | zero => simp
    | C => simp
    | add _ _ _ _ _ i j => exact fun h => add_mem (i h) (j h)
    | mul_X => exact fun _ => I.mul_mem_left _ (hx _)
  have zn : n = 0 := by
    by_contra h
    exact hn (fun _ hp => hU _ hp (pos _ _ hp h))
  subst n
  have g : 1 ∈ H 0 := SetLike.one_mem_graded _
  have ne : 1 ∉ U := by
    intro one
    apply hn
    intro p hp
    rw [← weightedHomogeneousComponent_eq_self hp,
      weightedHomogeneousComponent_zero (w := wt) p (fun _ => Nat.succ_ne_zero _)]
    simpa only [Algebra.smul_def, mul_one] using! U.smul_mem (p.coeff 0) one
  exact ⟨1, g, ne, 0, by simp, fun v => ⟨1, g, by simp, by simp⟩⟩

private lemma enough [Nonempty V] (B : Budget O h)
    (I : Ideal R) (hom : I.IsHomogeneous H) :
    ∃ b, ∀ n, T.Enough I n b := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h I ih =>
    by_cases Xs : ∀ a, X a ∈ I
    · exact ⟨0, T.base I Xs⟩
    obtain ⟨a, ha⟩ := not_forall.mp Xs
    have nt : I ≠ ⊤ := fun e => ha (e.symm ▸ Submodule.mem_top)
    have recCut (m : ℕ) (p : R) (gp : p ∈ H m) (np : p ∉ I) :
        ∃ b, ∀ n, T.Enough (I ⊔ Ideal.span {p}) n b := by
      apply ih
      · refine lt_of_le_not_ge le_sup_left (fun le => ?_)
        exact np ((le_sup_right.trans le) (Ideal.subset_span (Set.mem_singleton _)))
      · refine hom.sup (Ideal.homogeneous_span _ _ ?_)
        rintro q rfl
        exact ⟨m, gp⟩
    by_cases prI : I.IsPrime
    · obtain ⟨m, e, p, pm, he, gp, np, L⟩ := T.cut B I hom prI a ha
      obtain ⟨b, hb⟩ := recCut m p gp np
      refine ⟨b, fun n => ?_⟩
      induction n using Nat.strong_induction_on with
      | h n ih =>
        exact T.step I I hom gp e L (fun _ => I.mul_mem_left p) n b b b
          (hb n) (fun k h => ih k (by omega)) le_rfl (by omega)

    rw [hom.isPrime_iff, and_iff_right nt] at prI
    push Not at prI
    obtain ⟨p, q, ⟨m, gp⟩, ⟨j, gq⟩, pq, np, nq⟩ := prI
    obtain ⟨e, c, nc, L⟩ := T.bounded B p
    obtain ⟨b, hb⟩ := recCut m (C c*p) (c_mul_hom gp c) (c_mul_notMem nc np)
    obtain ⟨d, hd⟩ := recCut j q gq nq
    refine ⟨b+d+N*e, fun n => T.step I (I ⊔ Ideal.span {q}) hom (c_mul_hom gp c)
      e ?_ ?_ n _ b d (hb n) (fun k _ => hd k) (by omega) (by omega)⟩
    · intro v
      exact ⟨_, c_mul_hom gp c, by rw [sub_self]; exact zero_mem _,
        by rw [← mul_assoc, ← map_mul]; exact (L v).2⟩
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [mul_add, mul_assoc (C c) p (q*w), ← mul_assoc p q w]
      exact add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ (I.mul_mem_right w pq))

lemma vector [Nonempty V] (B : Budget O h) (hN : 0 < N) :
    ∃ b : ℕ, ∀ (n e : ℕ), (G)*n + b ≤ N*e → ∀ U : Submodule F R, ¬ H n ≤ U →
      ∃ p ∈ H n, p ∉ U ∧
        ∀ v, ∃ q ∈ H n, q-p ∈ U ∧ C (h v ^ e) * q ∈ T.lattice v := by
  have hom : (⊥ : Ideal R).IsHomogeneous H := by
    rw [← Ideal.span_empty]
    exact Ideal.homogeneous_span _ _ (by simp)
  obtain ⟨b, hb⟩ := T.enough B ⊥ hom
  refine ⟨b, fun n e ge U hU => ?_⟩
  obtain ⟨p, gp, np, d, gd, L⟩ := hb n U (by simp +contextual) hU
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left (gd.trans ge) hN)
  refine ⟨p, gp, np, fun v => ?_⟩
  obtain ⟨q, gq, dq, lq⟩ := L v
  refine ⟨q, gq, dq, ?_⟩
  rw [add_comm, pow_add, map_mul, mul_assoc]
  exact mul_mem (T.c_mem (pow_mem (B.integral v) _)) lq

end Test
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_DeterminantBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial

variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)

/-! ## Multilinear completion -/

open Function in
lemma completion {E I : Type} [AddCommGroup E] [Module F E]
    (H : Submodule F E) (ok : V → E → Prop)
    (vec : ∀ U : Submodule F E, ¬ H ≤ U →
      ∃ p ∈ H, p ∉ U ∧ ∀ v, ∃ q ∈ H, q-p ∈ U ∧ ok v q)
    (f : MultilinearMap F (fun _ : I => E) F)
    (s : Finset I) (x : I → E) (hx : ∀ i, x i ∈ H) (nx : f x ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, ∃ y : I → E, f y = c ∧ (∀ i, y i ∈ H) ∧
      (∀ i ∉ s, y i = x i) ∧ ∀ i ∈ s, ok v (y i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨_, nx, fun _ => ⟨_, rfl, hx, fun _ _ => rfl, by simp⟩⟩
  | @insert i s hi ih =>
    let U := ⨅ y : I → E, ⨅ (_ : ∀ j, y j ∈ H) (_ : ∀ j ∉ insert i s, y j = x j),
      LinearMap.ker (f.toLinearMap y i)
    have mem (z : E) : z ∈ U ↔ ∀ y : I → E, (∀ j, y j ∈ H) →
        (∀ j ∉ insert i s, y j = x j) → f.toLinearMap y i z = 0 := by
      simp only [U, Submodule.mem_iInf, LinearMap.mem_ker]
    have ne : ¬ H ≤ U := fun le => nx (by
      simpa using (mem (x i)).mp (le (hx i)) x hx (fun _ _ => rfl))
    obtain ⟨p, hp, np, lp⟩ := vec U ne
    rw [mem] at np
    push Not at np
    obtain ⟨y, hy, ey, ny⟩ := np
    obtain ⟨c, nc, L⟩ := ih (update y i p) (by
      intro j
      rw [update_apply]
      split
      · exact hp
      · apply hy) ny
    refine ⟨c, nc, fun v => ?_⟩
    obtain ⟨z, fz, hz, ez, lz⟩ := L v
    obtain ⟨q, hq, dq, lq⟩ := lp v
    have zi : z i = p := by simpa using ez i hi
    have zx : ∀ j ∉ insert i s, z j = x j := by
      intro j hj
      obtain ⟨ji, js⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      rw [ez j js, update_of_ne ji, ey j hj]
    refine ⟨update z i q, ?_, ?_, ?_, ?_⟩
    · have eq := (mem _).mp dq z hz zx
      rw [← zi, map_sub, sub_eq_zero] at eq
      exact eq.trans (by simp [fz])
    · intro j
      rw [update_apply]
      split
      · exact hq
      · apply hz
    · intro j hj; rw [update_of_ne (not_or.mp (mt Finset.mem_insert.mpr hj)).1, zx j hj]
    · intro j hj
      rw [update_apply]
      split
      · exact lq
      · apply lz
        exact (Finset.mem_insert.mp hj).resolve_left (by assumption)

/-! ## Triangular determinant under substitution -/

local notation "A" => Fin N × Fin r
local notation "Exp" => (A) →₀ ℕ
local notation "R" => Poly N r F

lemma split {d : Exp} (hd : d ≠ 0) :
    ∃ (a : A) (e : Exp), d = Finsupp.single a 1 + e := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hd
  exact ⟨a, exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero ha))⟩

lemma pot_single (a : A) : pot (Finsupp.single a 1) = r + a.2.val := by
  rw [pot, Finsupp.weight_single, one_smul]

lemma Tri.mul {p q : R} {d e : Exp} {x y : F}
    (hp : Tri p d x) (hq : Tri q e y) : Tri (p*q) (d+e) (x*y) := by
  have unique (i j : Exp) (low : pot (i+j) ≤ pot (d+e))
      (nz : p.coeff i * q.coeff j ≠ 0) : i = d ∧ j = e := by
    rw [map_add, map_add] at low
    rcases hp.up i (left_ne_zero_of_mul nz) with rfl|h <;>
      rcases hq.up j (right_ne_zero_of_mul nz) with rfl|h' <;> first | exact ⟨rfl, rfl⟩ | omega
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (d, e), hp.lead, hq.lead]
    · rintro ⟨i, j⟩ hij ne
      have sum : i+j = d+e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_contra nz
      obtain ⟨rfl, rfl⟩ := unique i j (by rw [sum]) nz
      exact ne rfl
    · simp
  · intro k nz
    refine or_iff_not_imp_right.mpr fun low => ?_
    rw [coeff_mul] at nz
    obtain ⟨⟨i, j⟩, hij, nz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have sum : i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    subst k
    obtain ⟨rfl, rfl⟩ := unique i j (le_of_not_gt low) nz'
    rfl

variable (v : V)

lemma tri_images (a : A) :
    Tri (T.images v a) (Finsupp.single a 1) (diag v a.2) := by
  refine ⟨T.images_diag v a.1 a.2, fun i nz => ?_⟩
  have wt_i := T.images_hom v a nz
  obtain ⟨⟨ℓ, j⟩, e, rfl⟩ := split (d := i) (by rintro rfl; simp [wt] at wt_i)
  rw [pot_single, map_add, pot_single]
  by_cases ze : e = 0
  · subst e
    simp only [add_zero] at nz wt_i
    obtain ⟨k, l⟩ := a
    have eq : ℓ = k := by simpa [Finsupp.weight_single, wt, Fin.val_inj] using wt_i
    subst k
    rcases lt_trichotomy j l with h | rfl | h
    · exact False.elim (nz (T.images_tri _ _ _ _ h))
    · left; simp
    · right; simpa using Fin.lt_def.mp h
  obtain ⟨b, f, rfl⟩ := split ze
  right
  rw [map_add, pot_single]
  omega

lemma tri_mono (d : Exp) :
    Tri (aeval (T.images v) (monomial d (1 : F))) d (∏ a : A, diag v a.2 ^ d a) := by
  induction d using WellFounded.induction (measure (pot (N := N) (r := r))).wf with
  | h d ih =>
    by_cases zd : d = 0
    · subst d
      simp only [monomial_zero', map_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        Finset.prod_const_one]
      refine ⟨by simp, fun i nz => Or.inl ?_⟩
      simpa [coeff_one, eq_comm] using nz
    obtain ⟨a, e, rfl⟩ := split zd
    have low : pot e < pot (Finsupp.single a 1 + e) := by
      rw [map_add, pot_single]
      omega
    rw [show monomial (Finsupp.single a 1 + e) (1 : F) = X a * monomial e 1 by
      simp [X], map_mul, aeval_X]
    simp_rw [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single a, Finsupp.single_eq_same, pow_one]
    · exact (T.tri_images v a).mul (ih e low)
    · intro b _ ne
      rw [Finsupp.single_eq_of_ne ne, pow_zero]
    · simp

variable {n : ℕ}
local notation "M" => Mons N r n

lemma det_tri {I : Type} [Fintype I] [DecidableEq I] (g : Matrix I I F)
    (f : I → ℕ) (hg : ∀ i j, g i j ≠ 0 → j = i ∨ f i < f j) :
    g.det = ∏ i, g i i := by
  let e := Fintype.equivFin I
  let := LinearOrder.lift' (fun i => toLex (f i, e i))
    (fun _ _ h => e.injective (congrArg (fun x => (ofLex x).2) h))
  refine Matrix.det_of_isUpperTriangular fun i j h => ?_
  by_contra nz
  exact h.not_gt (show i < j from Prod.Lex.left _ _ ((hg i j nz).resolve_left h.ne))

lemma det_mat :
    (T.mat v n).det = ∏ a : A, diag v a.2 ^ (∑ d : M, d.1 a) := by
  rw [det_tri _ (fun i => pot i.1)]
  · have lead (i : M) :
        T.mat v n i i = ∏ a : A, diag v a.2 ^ i.1 a := (T.tri_mono v i.1).lead
    simp_rw [lead, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_comm
  · exact fun i j => (Or.imp_left Subtype.ext) ∘ (T.tri_mono v i.1).up j.1

lemma mat_image (p : R) (hp : IsWeightedHomogeneous wt p n) (j : M) :
    (∑ i : M, p.coeff i.1 * T.mat v n i j) =
    (aeval (T.images v) p).coeff j.1 := by
  have expand : (∑ i : M, p.coeff i.1 • monomial i.1 (1 : F)) = p := by
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p q _ _ hp hq => simp only [MvPolynomial.coeff_add, add_smul, Finset.sum_add_distrib, hp, hq]
    | monomial d x hr =>
      let i : M := ⟨d, hr⟩
      simp [show d = i.1 from rfl, coeff_monomial, Subtype.val_inj,
        apply_ite (monomial _), ← map_smul]
  conv_rhs =>
    rw [← expand, map_sum, coeff_sum]
  simp_rw [map_smul, coeff_smul]
  rfl

include T in
lemma det_bound [Nonempty V] (B : Budget O h) (hN : 0 < N) :
    ∃ b, ∀ n e, (D+1)*n + b ≤ N*e →
    ∃ c : F, c ≠ 0 ∧ ∀ v,
      h v ^ (e * Fintype.card (Mons N r n)) *
        (c * ∏ a : A, diag v a.2 ^ (∑ d : Mons N r n, d.1 a)) ∈ O v := by
  obtain ⟨b, hb⟩ := T.vector B hN
  refine ⟨b, fun n e le => ?_⟩
  let I := Mons N r n
  let f : MultilinearMap F (fun _ : I => R) F :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap
      (fun _ => LinearMap.pi fun i : I => lcoeff F i.1)
  let x (i : I) : R := monomial i.1 1
  have nx : f x ≠ 0 := by
    change (coeffsMat x).det ≠ 0
    have eq : coeffsMat x = 1 := by
      ext i j
      simp [coeffsMat, x, coeff_monomial, Matrix.one_apply, Subtype.val_inj]
    rw [eq, Matrix.det_one]; exact one_ne_zero
  obtain ⟨c, nc, L⟩ := completion _ (fun v q => C (h v ^ e) * q ∈ T.lattice v)
    (hb n e le) f Finset.univ x (fun i => isWeightedHomogeneous_monomial _ _ _ i.2) nx
  refine ⟨c, nc, fun v => ?_⟩
  obtain ⟨y, dy, hy, -, ly⟩ := L v
  change (coeffsMat y).det = c at dy
  rw [pow_mul, ← dy, ← T.det_mat v, ← Matrix.det_mul, ← Matrix.det_smul, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [coeffsMat, Matrix.of_apply]
  rw [T.mat_image v _ (hy (σ j))]
  have z := T.mem_lattice.mp (ly (σ j) (Finset.mem_univ _)) j.1
  rwa [map_mul, aeval_C, algebraMap_eq, coeff_C_mul] at z

/-! ## Exponent count -/

lemma sum_exps_div (a : A) (q : ℕ) (hq : 0 < q) :
    (∑ d : M, d.1 a / q) = count N r n (q * wt a) := by
  let X' := { z : ℕ × (Exp) // (z.1 + 1) * (q*wt a) + Finsupp.weight wt z.2 = n }
  let f : X' → Σ d : M, Fin (d.1 a / q) := fun z =>
    ⟨⟨Finsupp.single a ((z.1.1 + 1)*q) + z.1.2, by
        rw [map_add, Finsupp.weight_single, smul_eq_mul, mul_assoc]
        exact z.2⟩, ⟨z.1.1, by
        apply Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq).mpr _)
        simp⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, d⟩, hd⟩ ⟨⟨j, e⟩, he⟩ h
      have eq : i = j := congrArg (fun z => z.2.val) h
      subst j
      have de : d = e := add_left_cancel (congrArg (fun z => z.1.val) h)
      subst e; rfl
    · rintro ⟨⟨d, hd⟩, i, hi⟩
      change i+1 ≤ d a / q at hi
      obtain ⟨e, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
        ((Nat.le_div_iff_mul_le hq).mp hi))
      rw [map_add, Finsupp.weight_single, smul_eq_mul, mul_assoc] at hd
      exact ⟨⟨⟨i, e⟩, hd⟩, rfl⟩
  change _ = Nat.card X'
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

lemma sum_exps (a : A) : (∑ d : M, d.1 a) = count N r n (wt a) := by
  simpa using sum_exps_div (n := n) a 1 one_pos

open Filter in
lemma floor_gain (k : ℕ) :
    ∃ N > 0, ∀ x : ℕ, k*x ≤ (∑ i : Fin N, x / (i.val+1)) + N := by
  obtain ⟨N, hN, g⟩ := ((eventually_gt_atTop 0).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_ge_atTop (k : ℝ)))).exists
  rw [← Fin.sum_univ_eq_sum_range] at g
  refine ⟨N, hN, fun x => ?_⟩
  have le : (k : ℝ)*x ≤ ∑ i : Fin N, ((x / (i.val+1) : ℕ) + (1 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg x)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < i.val+1)]
    exact_mod_cast (Nat.lt_mul_div_succ x (Nat.succ_pos i.val)).le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at le
  exact_mod_cast le

lemma total_bound (a : A) (ha : wt a = 1) :
    Fintype.card M * n ≤ N * r * (∑ d : M, d.1 a) := by
  calc
    _ = ∑ d : M, ∑ b : A, d.1 b * wt b := by
      symm
      have weight (d : M) : (∑ b : A, d.1 b * wt b) = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using d.property
      simp [weight]
    _ ≤ ∑ _b : A, (∑ d : M, d.1 a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      have de := sum_exps_div (n := n) a (wt b) (Nat.succ_pos _)
      rw [ha, mul_one] at de
      rw [← Finset.sum_mul, sum_exps, ← de, Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
    _ = _ := by simp

lemma gain_large (r k : ℕ) (hr : 0 < r) :
    ∃ N > 0, ∀ p > N, k*p*Fintype.card (Mons N r (N*p)) < gain N r (N*p) := by
  obtain ⟨N, hN, g⟩ := floor_gain ((k+1)*r)
  refine ⟨N, hN, fun p hp => ?_⟩
  let a : Fin N × Fin r := (⟨0, hN⟩, ⟨0, hr⟩)
  let I := Mons N r (N*p)
  have card : 0 < Fintype.card I := Fintype.card_pos_iff.mpr
    ⟨⟨Finsupp.single a (N*p), by rw [Finsupp.weight_single, show wt a = 1 from rfl,
      smul_eq_mul, mul_one]⟩⟩
  apply lt_of_add_lt_add_right (a := Fintype.card I * N)
  calc
    _ < k*p*Fintype.card I + Fintype.card I * p :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hp card) _
    _ = (k+1) * (Fintype.card I * p) := by ring
    _ ≤ (k+1) * (r * ∑ d : I, d.1 a) := by
      apply Nat.mul_le_mul_left
      apply Nat.le_of_mul_le_mul_left _ hN
      rw [mul_left_comm N, ← mul_assoc N r]
      exact total_bound a rfl
    _ ≤ ∑ d : I, ((∑ i : Fin N, d.1 a / (i.val+1)) + N) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => g _)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Finset.sum_comm]
      simp_rw [I, sum_exps_div a _ (Nat.succ_pos _), show wt a = 1 from rfl, mul_one]
      rfl

end Test
open Test

theorem cheapDeterminant_s843_oai : FiltrationDeterminantBound := by
  intro F V _ O h B r D diag tests k
  cases isEmpty_or_nonempty V
  · exact ⟨1, one_pos, 1, one_ne_zero, fun v => isEmptyElim v⟩
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨1, one_pos, 1, one_ne_zero, fun v => by simpa using B.integral v⟩
  obtain ⟨N, hN, g⟩ := gain_large r (k*(D+2)) hr
  obtain ⟨T⟩ := tests N hN
  obtain ⟨b, hb⟩ := T.det_bound B hN
  let p := b + N + 1
  let n := N * p
  let e := (D+2)*p
  have le : (D+1)*n + b ≤ N*e := calc
    _ ≤ (D+1)*n + n := by
      have bp : b ≤ p := by omega
      exact Nat.add_le_add_left (bp.trans (Nat.le_mul_of_pos_left p hN)) _
    _ = _ := by unfold n e; ring
  let w := e * Fintype.card (Mons N r n)
  let m := gain N r n
  have wm : w * k < m := by
    have : w*k = k*(D+2)*p*Fintype.card (Mons N r n) := by unfold w e; ring
    exact this.trans_lt (g p (by omega))
  obtain ⟨c, nc, L⟩ := hb n e le
  refine ⟨m, Nat.zero_le _ |>.trans_lt wm, c^k, pow_ne_zero _ nc, fun v => ?_⟩
  let z := ∏ i, diag v i
  specialize L v
  simp_rw [sum_exps, Fintype.prod_prod_type_right] at L
  have local_bound : h v ^ w * (c * z ^ m) ∈ O v := by
    simp only [wt, Finset.prod_pow_eq_pow_sum, Finset.prod_pow] at L
    exact L
  have bound := mul_mem (pow_mem (B.integral v) (m-w*k)) (pow_mem local_bound k)
  rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, Nat.sub_add_cancel wm.le,
    mul_pow, ← pow_mul, mul_comm m k, pow_mul, mul_comm (c^k), ← mul_assoc, ← mul_pow] at bound
  exact bound

end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.cheapDeterminant_s843_oai := @OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.cheapDeterminant_s843_oai
