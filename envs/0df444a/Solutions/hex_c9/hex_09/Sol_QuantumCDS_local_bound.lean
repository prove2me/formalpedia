-- Prove2me | solution 1 for QuantumCDS.local_bound
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:48:07.064632+00:00
-- url     : https://prove2.me/submissions/aa2a64bb-1062-465f-b813-f4c40bfb2862

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery
import Lean.Elab.Tactic.ElabTerm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Theorems.hex_b7.hex_55.Thm_QuantumCDS_recovery_bound

-- Quantum/Interfaces.lean

section

namespace QuantumCDS

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def mass (v : Wave X Y) : ℝ := ∑ s, ∑ x, ∑ y, ‖v s x y‖ ^ 2

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

/-- The version charging the smaller register in log dimension. -/
def DimensionBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ |bias (optimal w e)| →
      c * Real.sqrt n ≤ min (Real.logb 2 (Fintype.card L)) (Real.logb 2 (Fintype.card R)) ∧ c * Real.sqrt n ≤ communication U V

end
end QuantumCDS
end


-- Quantum/Operator.lean

section

namespace QuantumCDS

open scoped ComplexOrder

noncomputable section

variable {n : ℕ} {I A B : Type}

variable [Fintype I] [DecidableEq I]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V]

def output (w : Source L R) (e : Encoders n L R X Y U V) : Table n (Q × U) V :=
  fun x y i j => ∑ h, (w.p h : ℂ) * ∑ t,
    e.wave (w.state h) x y i.1.1 t (i.1.2,i.2) *
      star (e.wave (w.state h) x y j.1.1 t (j.1.2,j.2))

def width (L R : Type) [Fintype L] [Fintype R] : ℝ :=
  min (Real.logb 2 (Fintype.card L)) (Real.logb 2 (Fintype.card R))

def budget (n : ℕ) (cost : ℝ) : ℝ := 1 + cost + Real.logb 2 ((n:ℝ)+2)

def Preparation (cost : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U]
    [Fintype V], ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 → ∃ c : ℝ, 1 ≤ c ∧
  ∀ (n : ℕ) (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
    (w : Source L R) (e : Encoders n L R X Y U V),
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (M : Table n (Q × A) B),
    Prepared M c (budget n (cost L R U V)) ∧
    ∀ x y, |best (M x y) - optimal w e x y| ≤ η

def PriorPreparation := Preparation (fun L R _ _ => width L R)

def MessagePreparation := Preparation (fun _ _ U V => communication U V)

end
end QuantumCDS
end


-- Quantum/LossBasic.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

def D (s : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (s i : ℂ))

def V (M : Matrix I I ℂ) : Matrix I I ℂ :=
  (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary

lemma V_star (M : Matrix I I ℂ) : V M * (V M)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

lemma sn (M : Matrix I I ℂ) (i : I) : 0 ≤ singular M i :=
  Real.sqrt_nonneg _

lemma gram (M : Matrix I I ℂ) :
    (M * V M)ᴴ * (M * V M) = D (fun i => singular M i ^ 2) := by
  let h := posSemidef_conjTranspose_mul_self M
  have he := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc (V M)ᴴ, show V M =
    (h.isHermitian.eigenvectorUnitary : Matrix I I ℂ) from rfl, he]
  unfold D
  congr 1
  funext i
  simp only [singular, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  rfl

lemma sum_singular_of_gram {M U : Matrix I I ℂ} {s : I → ℝ}
    (hu : U * Uᴴ = 1) (hs : ∀ i, 0 ≤ s i)
    (h : (M * U)ᴴ * (M * U) = D (fun i => s i ^ 2)) (f : ℝ → ℝ) :
    ∑ i, f (singular M i) = ∑ i, f (s i) := by
  have hc : (Mᴴ * M).charpoly = (D (fun i => s i ^ 2)).charpoly := by
    rw [← h, conjTranspose_mul, mul_assoc, charpoly_mul_comm Uᴴ, mul_assoc, mul_assoc, hu, mul_one]
  have hr := (posSemidef_conjTranspose_mul_self M).isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc, D, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) hr.symm
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq (hs _)] at hh
    exact hh
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

lemma sum_singular_smul (c : ℂ) (M : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (c • M) i) = ∑ i, f (‖c‖ * singular M i) := by
  apply sum_singular_of_gram (V_star M) (fun i => mul_nonneg (norm_nonneg c) (sn M i))
  have hc : star c * c = (↑(‖c‖ ^ 2) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [smul_mul_assoc, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hc, gram]
  ext i j
  by_cases h : i = j <;> simp [D, h, mul_pow]

end Loss

open Loss

lemma nuclear_smul (c : ℂ) (M : Matrix I I ℂ) : nuclear (c • M) = ‖c‖ * nuclear M := by
  simpa only [nuclear, Finset.mul_sum, id_eq] using sum_singular_smul c M id

end
end QuantumCDS
end


-- Quantum/Spectrum.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

variable {L R : Type} [Fintype L] [Fintype R]

theorem density_psd (w : Source L R) : w.density.PosSemidef := by
  let v : Fin w.count → L × R → ℂ := fun i z => (w.state i).amp z.1 z.2
  have he : w.density = ∑ i, w.p i • vecMulVec (v i) (star (v i)) := by
    ext x y
    simp only [Source.density, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, mul_assoc, v]
  rw [he]
  exact posSemidef_sum _ fun i _ =>
    (posSemidef_vecMulVec_self_star _).smul (w.nonneg i)

theorem density_trace (w : Source L R) : w.density.trace = 1 := by
  unfold Matrix.trace
  simp only [diag_apply, Source.density]
  rw [sum_comm]
  calc
    _ = ∑ i, (w.p i : ℂ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← mul_sum, ← Complex.ofReal_sum, (w.state i).normalized, Complex.ofReal_one, mul_one]
    _ = 1 := by rw [← Complex.ofReal_sum, w.total, Complex.ofReal_one]

theorem left_psd (w : Source L R) : (left w).PosSemidef := by
  have he : left w = ∑ r : R, w.density.submatrix (fun i => (i,r)) (fun i => (i,r)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem right_psd (w : Source L R) : (right w).PosSemidef := by
  have he : right w = ∑ l : L, w.density.submatrix (fun i => (l,i)) (fun i => (l,i)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem left_trace (w : Source L R) : (left w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type] at h
  exact h

theorem right_trace (w : Source L R) : (right w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type_right] at h
  exact h

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem spectrum_sum (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hp.isHermitian.eigenvalues i = 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  exact ht

theorem spectrum_mem (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (i : I) :
    hp.isHermitian.eigenvalues i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hp.eigenvalues_nonneg i,
    (single_le_sum (f := hp.isHermitian.eigenvalues) (fun j _ => hp.eigenvalues_nonneg j)
      (mem_univ i)).trans_eq (spectrum_sum hp ht)⟩

theorem entropy_eq (hp : ρ.PosSemidef) :
    entropy ρ = ∑ i, hp.isHermitian.eigenvalues i *
      (-Real.logb 2 (hp.isHermitian.eigenvalues i)) := by
  rw [entropy, dif_pos hp.isHermitian]
  simp only [mul_neg]

theorem entropy_term_nonneg (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (i : I) :
    0 ≤ hp.isHermitian.eigenvalues i * (-Real.logb 2 (hp.isHermitian.eigenvalues i)) := by
  obtain ⟨h0,h1⟩ := spectrum_mem hp ht i
  exact mul_nonneg h0 (neg_nonneg.mpr (Real.logb_nonpos (by norm_num) h0 h1))

theorem entropy_nonneg (hp : ρ.PosSemidef) (ht : ρ.trace = 1) : 0 ≤ entropy ρ := by
  rw [entropy_eq hp]
  exact sum_nonneg fun i _ => entropy_term_nonneg hp ht i

end QuantumCDS
end


-- Quantum/ProjectionNuclear.lean

section

namespace QuantumCDS

open Finset Matrix

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem singular_sum_sq (M : Matrix I I ℂ) :
    (∑ i, singular M i ^ 2) = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hp := posSemidef_conjTranspose_mul_self M
  have he (i : I) : singular M i ^ 2 = hp.isHermitian.eigenvalues i :=
    Real.sq_sqrt (hp.eigenvalues_nonneg i)
  apply Complex.ofReal_injective
  simp only [he, Complex.ofReal_sum]
  have ht := hp.isHermitian.trace_eq_sum_eigenvalues
  refine Eq.trans ht.symm ?_
  unfold Matrix.trace
  rw [sum_comm (f := fun i j => ((‖M i j‖ ^ 2 : ℝ) : ℂ))]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem nuclear_of_entrywise {a : ℝ} (ha : 0 ≤ a) (h : ∀ i j, ‖M i j‖ ≤ a) :
    nuclear M ≤ (Fintype.card I : ℝ)^2 * a := by
  have hh : (∑ i, ∑ j, ‖M i j‖ ^ 2) ≤ (Fintype.card I : ℝ)^2 * a^2 := by
    calc
      _ ≤ ∑ _ : I, ∑ _ : I, a^2 := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = _ := by simp; ring
  have hsing (i : I) : singular M i ≤ (Fintype.card I : ℝ) * a := by
    rw [← singular_sum_sq] at hh
    have hs := (single_le_sum (f := fun j => singular M j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hh
    rw [← mul_pow] at hs
    exact le_of_sq_le_sq hs (by positivity)
  calc
    _ ≤ ∑ _ : I, (Fintype.card I : ℝ) * a := sum_le_sum fun i _ => hsing i
    _ = _ := by simp; ring

theorem one_sub_density (h : density M) : (1 - M).PosSemidef := by
  rcases h with ⟨hp, ht⟩
  let D := diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues : I → ℂ)
  have hd : (1 - D).PosSemidef := by
    unfold D
    rw [← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    change (↑(hp.isHermitian.eigenvalues i) : ℂ) ≤ 1
    simpa [Complex.le_def] using (spectrum_mem hp ht i).2
  have hh := hd.mul_mul_conjTranspose_same
    (hp.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
  rw [← Matrix.star_eq_conjTranspose, mul_sub, sub_mul, mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self] at hh
  conv => arg 1; rhs; rw [hp.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact hh

theorem density_bounded {b : ℝ} (h : density M) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    boundedSpectrum M b := by
  have hs : (0:ℂ) ≤ (↑((2:ℝ)^b) : ℂ) - (Fintype.card I : ℂ) := by
    rw [sub_nonneg]
    exact_mod_cast hb
  have ht := (PosSemidef.one (n := I) (R := ℂ)).smul hs
  have hh := (one_sub_density h).smul (by positivity : 0 ≤ (Fintype.card I : ℂ))
  have hsum := ht.add hh
  rw [sub_smul, smul_sub, sub_add_sub_cancel] at hsum
  exact hsum

end QuantumCDS
end


-- Quantum/Truncate.lean

section

namespace QuantumCDS

noncomputable section

open Matrix Finset

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

/-- Indices retained in the spectral truncation of the marginal. -/
def retained (hp : ρ.PosSemidef) (β : ℝ) : Finset I :=
  univ.filter fun i =>
    0 < hp.isHermitian.eigenvalues i ∧
    -Real.logb 2 (hp.isHermitian.eigenvalues i) ≤ entropy ρ / β

theorem mem_retained (hp : ρ.PosSemidef) (β : ℝ) (i : I) :
    i ∈ retained hp β ↔ 0 < hp.isHermitian.eigenvalues i ∧
      -Real.logb 2 (hp.isHermitian.eigenvalues i) ≤ entropy ρ / β := by
  simp [retained]

variable (hp : ρ.PosSemidef) (ht : ρ.trace = 1) {β : ℝ}

include ht in
theorem omitted_mass (hb : 0 < β) :
    (∑ i ∈ (retained hp β)ᶜ, hp.isHermitian.eigenvalues i) ≤ β := by
  let p := hp.isHermitian.eigenvalues
  let t := entropy ρ / β
  let omitted := (retained hp β)ᶜ
  have ht0 : 0 ≤ t := div_nonneg (entropy_nonneg hp ht) hb.le
  have low (i : I) (hi : i ∈ omitted) (hpos : 0 < p i) :
      p i * t < p i * (-Real.logb 2 (p i)) := by
    refine mul_lt_mul_of_pos_left (lt_of_not_ge ?_) hpos
    exact fun h => (mem_compl.mp hi) ((mem_retained hp β i).mpr ⟨hpos,h⟩)
  by_contra! h
  obtain ⟨i,hi,hpos⟩ : ∃ i ∈ omitted, 0 < p i := by
    by_contra! hall
    exact (hb.trans h).not_ge (sum_nonpos hall)
  have impossible : entropy ρ < entropy ρ := by
    calc
      entropy ρ = β * t := (mul_div_cancel₀ _ hb.ne').symm
      _ ≤ (∑ i ∈ omitted, p i) * t := mul_le_mul_of_nonneg_right h.le ht0
      _ = ∑ i ∈ omitted, p i * t := sum_mul _ _ _
      _ < ∑ i ∈ omitted, p i * (-Real.logb 2 (p i)) := by
        refine sum_lt_sum (fun j hj => ?_) ⟨i,hi,low i hi hpos⟩
        rcases (hp.eigenvalues_nonneg j).eq_or_lt with hz | hz
        · change 0 = p j at hz
          simp [← hz]
        exact (low j hj hz).le
      _ ≤ ∑ i, p i * (-Real.logb 2 (p i)) := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun j _ _ => entropy_term_nonneg hp ht j)
      _ = entropy ρ := (entropy_eq hp).symm
  exact lt_irrefl _ impossible

include ht in
theorem retained_mass (hb : 0 < β) :
    1 - β ≤ ∑ i ∈ retained hp β, hp.isHermitian.eigenvalues i := by
  have h := sum_compl_add_sum (retained hp β) hp.isHermitian.eigenvalues
  rw [spectrum_sum hp ht] at h
  linarith only [h, omitted_mass hp ht hb]

include ht in
theorem retained_nonempty (hb : 0 < β) (hb1 : β < 1) : (retained hp β).Nonempty := by
  by_contra! hempty
  have h := retained_mass hp ht hb
  rw [hempty, sum_empty] at h
  linarith

include ht in
theorem retained_card :
    ((retained hp β).card : ℝ) ≤ (2:ℝ) ^ (entropy ρ / β) := by
  have hbound (i : I) (hi : i ∈ retained hp β) :
      (2:ℝ) ^ (-(entropy ρ / β)) ≤ hp.isHermitian.eigenvalues i := by
    obtain ⟨h0,h1⟩ := (mem_retained hp β i).mp hi
    apply (Real.le_logb_iff_rpow_le (by norm_num) h0).mp
    linarith only [h1]
  have hle : (∑ _i ∈ retained hp β, (2:ℝ) ^ (-(entropy ρ / β))) ≤ 1 := by
    exact (sum_le_sum hbound).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp.eigenvalues_nonneg j)).trans_eq
        (spectrum_sum hp ht))
  rw [sum_const, nsmul_eq_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul] at hle
  exact hle

include ht in
theorem retained_log_card (hb : 0 < β) (hb1 : β < 1) :
    Real.logb 2 (retained hp β).card ≤ entropy ρ / β := by
  have hpos : 0 < ((retained hp β).card : ℝ) := by
    exact_mod_cast card_pos.mpr (retained_nonempty hp ht hb hb1)
  exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr (retained_card hp ht)

end
end QuantumCDS
end


-- Quantum/Monogamy.lean

section

namespace QuantumCDS

/-- A single Bell projection cannot increase the squared norm. -/
theorem bell_le_one (v : Fin 2 → Fin 2 → ℂ) :
    ‖∑ s, v s s‖ ^ 2 / 2 ≤ ∑ s, ∑ a, ‖v s a‖^2 := by
  simp only [Fin.sum_univ_two]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v 0 0) (v 1 1)) 2
  nlinarith only [h, sq_nonneg (‖v 0 0‖ - ‖v 1 1‖), sq_nonneg ‖v 0 1‖, sq_nonneg ‖v 1 0‖]

end QuantumCDS
end


-- Quantum/Decode.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Collect the two outputs of an isometric decoder. -/
private theorem preserve (d : Decoder X) (v : X → ℂ) :
    (∑ i : d.Env, ∑ a : Q, ‖∑ x, d.op.amp (a,i) x * v x‖ ^ 2) = ∑ x, ‖v x‖ ^ 2 := by
  have h := d.op.preserves v
  rw [Fintype.sum_prod_type_right] at h
  exact h

theorem score_le_mass (v : Wave X Y) (b : Decoder Y) : score v b ≤ mass v := by
  unfold score mass
  rw [sum_comm (f := fun s x => ∑ y, ‖v s x y‖ ^ 2), sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [sum_div]
  calc
    _ ≤ ∑ j : b.Env, ∑ s, ∑ z : Q, ‖∑ y, b.op.amp (z,j) y * v s x y‖ ^ 2 :=
      sum_le_sum fun j _ => bell_le_one (fun s z => ∑ y, b.op.amp (z,j) y * v s x y)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun s _ => preserve b (v s x)

end
end QuantumCDS
end


-- Quantum/Optimal.lean

section

namespace QuantumCDS

open Finset

noncomputable section

/-- Output the zero qubit and pass the input on to the environment. -/
def Decoder.discard (Y : Type) [Fintype Y] : Decoder Y := by
  classical
  refine ⟨Y, ⟨fun p y => if p.1 = 0 ∧ p.2 = y then 1 else 0, ?_⟩⟩
  intro v
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

variable {X Y : Type} [Fintype X] [Fintype Y]

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

theorem encode_mass (v : Pure L R) (a : Iso L (Q × X × U)) (b : Iso R (Y × V)) :
    mass (encode v a b) = 1 := by
  unfold mass
  simp only [Fintype.sum_prod_type, encode]
  calc
    _ = ∑ s, ∑ x, ∑ u, ∑ y, ∑ z, ‖∑ l, a.amp (s,x,u) l * ∑ r,
          b.amp (y,z) r * v.amp l r‖ ^ 2 := by
        exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ sxu : Q × X × U, ∑ yz : Y × V, ‖∑ l, a.amp sxu l * ∑ r,
          b.amp yz r * v.amp l r‖ ^ 2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ yz : Y × V, ∑ l, ‖∑ r, b.amp yz r * v.amp l r‖ ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun yz _ => a.preserves (fun l => ∑ r, b.amp yz r * v.amp l r)
    _ = 1 := by
        rw [sum_comm, ← v.normalized]
        exact sum_congr rfl fun l _ => b.preserves (v.amp l)

theorem score_nonneg (v : Wave X Y) (d : Decoder Y) : 0 ≤ score v d := by
  unfold score
  positivity

theorem recover_mem (w : Source L R) (e : Encoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) : recover w e x y d ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (score_nonneg _ _)
  · calc
      _ ≤ ∑ i, w.p i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((score_le_mass _ _).trans_eq (encode_mass (w.state i) (e.a x) (e.b y))) (w.nonneg i)
      _ = 1 := by simpa only [mul_one] using w.total

theorem recover_le_optimal (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) : recover w e x y d ≤ optimal w e x y := by
  apply le_csSup _ (Set.mem_range_self d)
  exact ⟨1, by rintro _ ⟨d',rfl⟩; exact (recover_mem w e x y d').2⟩

end
end QuantumCDS
end


-- Quantum/Basis.lean

section

namespace QuantumCDS

namespace Compression

noncomputable section

open Finset Matrix

open scoped ComplexOrder

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

def applyIso (a : Iso L A) (v : L → ℂ) (i : A) := ∑ l, a.amp i l * v l

def pair (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) : ℂ :=
  ∑ l, a.amp i l * ∑ r, b.amp j r * v l r

theorem pair_swap (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) :
    pair a b v i j = pair b a (fun r l => v l r) j i := by
  simp only [pair, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_row (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) :
    (∑ j, ‖pair a b v i j‖ ^ 2) = ∑ r, ‖∑ l, a.amp i l * v l r‖ ^ 2 := by
  simp_rw [pair_swap a b]
  exact b.preserves (fun r => ∑ l, a.amp i l * v l r)

theorem pair_preserves (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) :
    (∑ i, ∑ j, ‖pair a b v i j‖ ^ 2) = ∑ l, ∑ r, ‖v l r‖ ^ 2 := by
  simp_rw [pair_row]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun r _ => a.preserves (fun l => v l r)

def comp (a : Iso A X) (b : Iso L A) : Iso L X where
  amp := fun x l => ∑ i, a.amp x i * b.amp i l
  preserves v := by
    have h (x : X) : (∑ l, (∑ i, a.amp x i * b.amp i l) * v l) =
        ∑ i, a.amp x i * applyIso b v i := by
      simp only [applyIso, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    simp_rw [h]
    rw [a.preserves]
    exact b.preserves v

theorem pair_comp_left (a : Iso A X) (b : Iso L A) (c : Iso R B)
    (v : L → R → ℂ) (x : X) (j : B) :
    pair (comp a b) c v x j = ∑ i, a.amp x i * pair b c v i j := by
  suffices hh : ∀ w : L → ℂ, (∑ l, (comp a b).amp x l * w l) =
      ∑ i, a.amp x i * ∑ l, b.amp i l * w l from
    hh (fun l => ∑ r, c.amp j r * v l r)
  intro w
  simp only [comp, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem pair_comp (a : Iso A X) (b : Iso B Y) (c : Iso L A) (d : Iso R B)
    (v : L → R → ℂ) :
    pair (comp a c) (comp b d) v = pair a b (pair c d v) := by
  funext x y
  rw [pair_comp_left]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_swap, pair_comp_left]
  simp_rw [pair_swap c d]

/-- Prepended local isometries. -/
def adapt (e : Encoders n L R X Y U V) (a : Iso A L) (b : Iso B R) :
    Encoders n A B X Y U V where
  a x := comp (e.a x) a
  b y := comp (e.b y) b

def transform (v : Pure L R) (a : Iso L A) (b : Iso R B) : Pure A B where
  amp := pair a b v.amp
  normalized := (pair_preserves a b v.amp).trans v.normalized

theorem wave_adapt (e : Encoders n L R X Y U V) (a : Iso A L) (b : Iso B R)
    (v : Pure A B) (x y : Word n) :
    (adapt e a b).wave v x y = e.wave (transform v a b) x y := by
  funext s t u
  exact congrFun (congrFun (pair_comp (e.a x) (e.b y) a b v.amp) (s,t.1,u.1)) (t.2,u.2)

/-- A unitary matrix gives an isometry in the formulation of the theorem. -/
def unitIso [DecidableEq L] (u : unitaryGroup L ℂ) : Iso L L where
  amp := u.val
  preserves v := by
    have h : star (u.val *ᵥ v) ⬝ᵥ (u.val *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        show u.valᴴ * u.val = 1 from u.property.1, one_mulVec]
    have eq (z : L → ℂ) : ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj,
        Pi.star_apply, Complex.star_def]
      exact sum_congr rfl fun i _ => mul_comm _ _
    apply Complex.ofReal_injective
    exact (eq (u.val *ᵥ v)).trans (h.trans (eq v).symm)

theorem pair_inverse [DecidableEq L] [DecidableEq R]
    (a : unitaryGroup L ℂ) (b : unitaryGroup R ℂ) (v : L → R → ℂ) :
    pair (unitIso a) (unitIso b) (pair (unitIso (star a)) (unitIso (star b)) v) = v := by
  rw [← pair_comp]
  have h {I : Type} [Fintype I] [DecidableEq I] (u : unitaryGroup I ℂ) :
      (comp (unitIso u) (unitIso (star u))).amp = (1 : Matrix I I ℂ) := by
    funext x y
    exact congrFun (congrFun u.property.2 x) y
  funext l r
  simp [pair, h, Matrix.one_apply]

def rotate [DecidableEq L] [DecidableEq R] (w : Source L R)
    (a : unitaryGroup L ℂ) (b : unitaryGroup R ℂ) : Source L R where
  count := w.count
  p := w.p
  nonneg := w.nonneg
  total := w.total
  state i := transform (w.state i) (unitIso (star a)) (unitIso (star b))

theorem rotate_optimal [DecidableEq L] [DecidableEq R] (w : Source L R)
    (e : Encoders n L R X Y U V) (a : unitaryGroup L ℂ) (b : unitaryGroup R ℂ) :
    optimal (rotate w a b) (adapt e (unitIso a) (unitIso b)) = optimal w e := by
  have he (i : Fin w.count) :
      transform ((rotate w a b).state i) (unitIso a) (unitIso b) = w.state i := by
    cases hv : w.state i
    unfold rotate
    dsimp only
    rw [hv]
    simp [transform, pair_inverse]
  funext x y
  have hr : recover (rotate w a b) (adapt e (unitIso a) (unitIso b)) x y = recover w e x y := by
    funext d
    unfold recover
    simp_rw [wave_adapt]
    exact sum_congr rfl fun i _ => congrArg (fun v => w.p i * score (e.wave v x y) d) (he i)
  rw [optimal, optimal, hr]

private theorem eigenweight {I : Type} [Fintype I] [DecidableEq L]
    {ρ : Matrix L L ℂ} (hp : ρ.PosSemidef) (p : I → ℝ) (v : I → L → R → ℂ)
    (h : ∀ l l', ρ l l' = ∑ r, ∑ i, (p i : ℂ) * v i l r * star (v i l' r)) (l : L) :
    (∑ i, p i * ∑ r, ‖∑ j, (unitIso (star hp.isHermitian.eigenvectorUnitary)).amp l j *
      v i j r‖ ^ 2) = hp.isHermitian.eigenvalues l := by
  let M := (star hp.isHermitian.eigenvectorUnitary).val
  have he : (M * ρ * Mᴴ) l l = (hp.isHermitian.eigenvalues l : ℂ) := by
    have hc := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hc
    exact (congrFun (congrFun hc l) l).trans (diagonal_apply_eq _ _)
  apply Complex.ofReal_injective
  rw [← he]
  change ((∑ i, p i * ∑ r, ‖∑ j, M l j * v i j r‖ ^ 2 : ℝ) : ℂ) = _
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj,
    ← Complex.star_def, star_sum, star_mul, Matrix.mul_apply, conjTranspose_apply, h, mul_sum,
    sum_mul]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext r; rw [sum_comm]
    arg 2; ext j; rw [sum_comm]
  conv_rhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- Both marginals are diagonal in these local coordinates. -/
def diagonalize [DecidableEq L] [DecidableEq R] (w : Source L R) : Source L R :=
  rotate w (left_psd w).isHermitian.eigenvectorUnitary
    (right_psd w).isHermitian.eigenvectorUnitary

theorem diagonalize_left [DecidableEq L] [DecidableEq R] (w : Source L R) (l : L) :
    (∑ i, (diagonalize w).p i * ∑ r, ‖((diagonalize w).state i).amp l r‖ ^ 2) =
      (left_psd w).isHermitian.eigenvalues l := by
  refine Eq.trans ?_ (eigenweight (left_psd w) w.p (fun i => (w.state i).amp)
    (fun _ _ => rfl) l)
  exact sum_congr rfl fun i _ => congrArg (fun z => w.p i * z)
    (pair_row (unitIso (star (left_psd w).isHermitian.eigenvectorUnitary))
      (unitIso (star (right_psd w).isHermitian.eigenvectorUnitary)) (w.state i).amp l)

theorem diagonalize_right [DecidableEq L] [DecidableEq R] (w : Source L R) (r : R) :
    (∑ i, (diagonalize w).p i * ∑ l, ‖((diagonalize w).state i).amp l r‖ ^ 2) =
      (right_psd w).isHermitian.eigenvalues r := by
  refine Eq.trans ?_ (eigenweight (right_psd w) w.p (fun i r l => (w.state i).amp l r)
    (fun _ _ => rfl) r)
  let a := unitIso (star (left_psd w).isHermitian.eigenvectorUnitary)
  let b := unitIso (star (right_psd w).isHermitian.eigenvectorUnitary)
  refine sum_congr rfl fun i _ => congrArg (fun z => w.p i * z) ?_
  change (∑ l, ‖pair a b (w.state i).amp l r‖ ^ 2) = _
  simp_rw [pair_swap a b]
  exact pair_row b a (fun r l => (w.state i).amp l r) r

end
end Compression
end QuantumCDS
end


-- Quantum/Stability.lean

section

namespace QuantumCDS

namespace Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

def energy (v : L → R → ℂ) : ℝ := ∑ l, ∑ r, ‖v l r‖ ^ 2

theorem energy_nonneg (v : L → R → ℂ) : 0 ≤ energy v := by
  unfold energy
  positivity

def raw (e : Encoders n L R X Y U V) (x y : Word n) (v : L → R → ℂ) :
    Wave (X × Y) (U × V) :=
  fun s t u => pair (e.a x) (e.b y) v (s,t.1,u.1) (t.2,u.2)

variable (e : Encoders n L R X Y U V) (x y : Word n) (d : Decoder (U × V))

theorem raw_mass (v : L → R → ℂ) : mass (raw e x y v) = energy v := by
  refine Eq.trans ?_ (pair_preserves (e.a x) (e.b y) v)
  simp only [mass, raw, Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_comm

def test (v : L → R → ℂ) : ℝ := score (raw e x y v) d

theorem test_le (v : L → R → ℂ) : test e x y d v ≤ energy v :=
  (score_le_mass _ _).trans_eq (raw_mass e x y v)

theorem test_scale (v : L → R → ℂ) (c : ℂ) :
    test e x y d (fun i j => c * v i j) = ‖c‖ ^ 2 * test e x y d v := by
  have move {T : Type} [Fintype T] (f g : T → ℂ) :
      (∑ i, f i * (c * g i)) = c * ∑ i, f i * g i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [test, score, raw, pair, move, ← mul_sum, norm_mul, mul_pow, mul_div_assoc]

private theorem diff_sq (v w : ℂ) {t : ℝ} (ht : 0 < t) :
    t * (‖v‖ ^ 2 - ‖w‖ ^ 2) ≤ t ^ 2 * ‖v‖ ^ 2 + ‖v - w‖ ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left (norm_sub_norm_le v w)
    (show 0 ≤ 2 * t * ‖v‖ by positivity)
  have h₂ := mul_nonneg ht.le (sq_nonneg (‖v‖ - ‖w‖))
  linarith only [h₁,h₂,sq_nonneg (t * ‖v‖ - ‖v - w‖)]

theorem score_diff (v w : Wave X Y) (b : Decoder Y) {t : ℝ} (ht : 0 < t) :
    t * (score v b - score w b) ≤ t ^ 2 * score v b + score (v - w) b := by
  unfold score
  simp only [← sub_div, ← mul_div_assoc, ← add_div, Pi.sub_apply, mul_sub, sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  conv_rhs => rhs; simp only [sum_sub_distrib]
  exact diff_sq _ _ ht

theorem test_diff (v w : L → R → ℂ) {t : ℝ} (ht : 0 < t) :
    t * (test e x y d v - test e x y d w) ≤ t ^ 2 * energy v + energy (v - w) := by
  have he : raw e x y v - raw e x y w = raw e x y (v - w) := by
    funext s i j
    simp only [raw, pair, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have h := score_diff (raw e x y v) (raw e x y w) d ht
  rw [he] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (test_le e x y d v) (sq_nonneg _))
    (test_le e x y d (v - w)))

end
end Compression
end QuantumCDS
end


-- Quantum/Cut.lean

section

namespace QuantumCDS

namespace Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable (S : Finset L) (T : Finset R)

private theorem supported_sum {M : Type} [AddCommMonoid M] (f : L → M) (g : S → M)
    (h0 : ∀ l ∉ S, f l = 0) (h1 : ∀ l : S, f l = g l) :
    (∑ l, f l) = ∑ l, g l := by
  rw [← sum_subset (subset_univ S) (fun l _ hl => h0 l hl), ← sum_coe_sort]
  exact sum_congr rfl fun l _ => h1 l

def cutIso (a : Iso L A) : Iso S A where
  amp := fun i l => a.amp i l
  preserves v := by
    classical
    let u : L → ℂ := fun l => if hl : l ∈ S then v ⟨l,hl⟩ else 0
    have hu (i : A) : (∑ l : S, a.amp i l * v l) = ∑ l, a.amp i l * u l := by
      exact (supported_sum S _ _ (by intro l hl; simp [u,hl]) (by intro l; simp [u])).symm
    simp_rw [hu]
    rw [a.preserves]
    exact supported_sum S _ _ (by intro l hl; simp [u,hl]) (by intro l; simp [u])

def cutEncoders (e : Encoders n L R X Y U V) : Encoders n S T X Y U V where
  a x := cutIso S (e.a x)
  b y := cutIso T (e.b y)

def cut (v : L → R → ℂ) : S → T → ℂ := fun l r => v l r

variable [DecidableEq L] [DecidableEq R]

def mask (v : L → R → ℂ) (l : L) (r : R) : ℂ :=
  if l ∈ S then if r ∈ T then v l r else 0 else 0

theorem test_mask (e : Encoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) (v : L → R → ℂ) :
    test e x y d (mask S T v) = test (cutEncoders S T e) x y d (cut S T v) := by
  apply congrArg (fun w => score w d)
  funext s i j
  unfold raw pair
  refine supported_sum S _ _ (by intro l hl; simp [mask, hl]) ?_
  intro l
  change _ = (e.a x).amp (s,i.1,j.1) l * _
  apply congrArg ((e.a x).amp (s,i.1,j.1) l * ·)
  exact supported_sum T _ _ (by intro r hr; simp [mask, hr])
    (by intro r; simp [mask, cut, cutEncoders, cutIso])

theorem energy_mask (v : L → R → ℂ) :
    energy (mask S T v) = energy (cut S T v) := by
  refine supported_sum S _ _ (by intro l hl; simp [mask,hl]) ?_
  intro l
  exact supported_sum T _ _ (by intro r hr; simp [mask,hr]) (by intro r; simp [mask,cut])

theorem split_energy (v : L → R → ℂ) :
    energy (v - mask S T v) + energy (mask S T v) = energy v := by
  unfold energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hl : l ∈ S <;> by_cases hr : r ∈ T <;> simp [mask, hl, hr]

theorem tail_energy (v : L → R → ℂ) :
    energy (v - mask S T v) ≤
      (∑ l ∈ Sᶜ, ∑ r, ‖v l r‖ ^ 2) + (∑ r ∈ Tᶜ, ∑ l, ‖v l r‖ ^ 2) := by
  unfold energy
  have ss (l : L) :
      ∑ r, ‖(v - mask S T v) l r‖ ^ 2 =
        if l ∈ S then ∑ r ∈ Tᶜ, ‖v l r‖ ^ 2 else ∑ r, ‖v l r‖ ^ 2 := by
    by_cases h : l ∈ S
    · simp only [h, ↓reduceIte]
      rw [← sum_subset (subset_univ Tᶜ) (by intro r _ hr; simp [mask,h,show r ∈ T by simpa using hr])]
      exact sum_congr rfl fun r hr => by simp [mask,h,mem_compl.mp hr]
    · simp [mask,h]
  simp_rw [ss]
  rw [← sum_compl_add_sum S, sum_comm (s := Tᶜ)]
  refine add_le_add (le_of_eq ?_) ?_
  · exact sum_congr rfl fun l hl => if_neg (mem_compl.mp hl)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity))
    exact le_of_eq (sum_congr rfl fun l hl => if_pos hl)

/-- Average weight removed from the original ensemble. -/
def loss (w : Source L R) : ℝ :=
  ∑ i, w.p i * energy ((w.state i).amp - mask S T (w.state i).amp)

theorem loss_nonneg (w : Source L R) : 0 ≤ loss S T w :=
  sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (energy_nonneg _)

theorem kept_weight (w : Source L R) :
    (∑ i, w.p i * energy (cut S T (w.state i).amp)) = 1 - loss S T w := by
  rw [eq_sub_iff_add_eq, loss, ← sum_add_distrib, ← w.total]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← energy_mask, add_comm, split_energy,
    show energy (w.state i).amp = 1 from (w.state i).normalized, mul_one]

theorem loss_diagonalize (w : Source L R) {β : ℝ} (hb : 0 < β) :
    loss (retained (left_psd w) β) (retained (right_psd w) β) (diagonalize w) ≤ 2 * β := by
  let S := retained (left_psd w) β
  let T := retained (right_psd w) β
  let v := diagonalize w
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (tail_energy S T (v.state i).amp) (v.nonneg i)) ?_
  simp only [mul_add, sum_add_distrib]
  rw [two_mul]
  apply add_le_add
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
    refine le_trans (le_of_eq ?_) (omitted_mass (left_psd w) (left_trace w) hb)
    exact sum_congr rfl fun l _ => diagonalize_left w l
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
    refine le_trans (le_of_eq ?_) (omitted_mass (right_psd w) (right_trace w) hb)
    exact sum_congr rfl fun r _ => diagonalize_right w r

end
end Compression
end QuantumCDS
end


-- Quantum/Normalize.lean

section

namespace QuantumCDS

namespace Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

private theorem normalize [Nonempty L] [Nonempty R] (v : L → R → ℂ) :
    ∃ z : Pure L R, v = fun l r => (Real.sqrt (energy v) : ℂ) * z.amp l r := by
  classical
  by_cases h : 0 < energy v
  · have hc : (Real.sqrt (energy v) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr h).ne'
    refine ⟨⟨fun l r => v l r / (Real.sqrt (energy v) : ℂ), ?_⟩, ?_⟩
    · simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt h.le, ← sum_div]
      exact div_self h.ne'
    · funext l r
      exact (mul_div_cancel₀ _ hc).symm
  · have hz := le_antisymm (le_of_not_gt h) (energy_nonneg v)
    obtain ⟨l₀⟩ := ‹Nonempty L›
    obtain ⟨r₀⟩ := ‹Nonempty R›
    refine ⟨⟨fun l r => if l = l₀ then if r = r₀ then 1 else 0 else 0, ?_⟩, ?_⟩
    · simp [apply_ite, ite_pow]
    · funext l r
      have hlt : ‖v l r‖ ^ 2 ≤ energy v := by
        exact (single_le_sum (f := fun j => ‖v l j‖ ^ 2) (fun _ _ => by positivity)
          (mem_univ r)).trans (single_le_sum (f := fun i => ∑ j, ‖v i j‖ ^ 2)
          (fun _ _ => by positivity) (mem_univ l))
      have hn : ‖v l r‖ = 0 := by nlinarith only [hz,hlt]
      simp only [norm_eq_zero.mp hn, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

variable [DecidableEq L] [DecidableEq R]

variable (S : Finset L) (T : Finset R) (w : Source L R)
  (e : Encoders n L R X Y U V)

def projected (x y : Word n) (d : Decoder (U × V)) : ℝ :=
  ∑ i, w.p i * test e x y d (mask S T (w.state i).amp)

theorem normalized_source (hs : S.Nonempty) (ht : T.Nonempty)
    (h : loss S T w < 1) :
    ∃ z : Source S T, ∀ x y d, (1 - loss S T w) * recover z (cutEncoders S T e) x y d =
      projected S T w e x y d := by
  let _ : Nonempty S := hs.to_subtype
  let _ : Nonempty T := ht.to_subtype
  let u := fun i => cut S T (w.state i).amp
  choose z hz using fun i => normalize (u i)
  let q := 1 - loss S T w
  have hq : 0 < q := sub_pos.mpr h
  let p := fun i => w.p i * energy (u i) / q
  have h0 (i) : 0 ≤ p i :=
    div_nonneg (mul_nonneg (w.nonneg i) (energy_nonneg _)) hq.le
  have h1 : ∑ i, p i = 1 := by
    unfold p u
    rw [← sum_div, kept_weight]
    exact div_self hq.ne'
  refine ⟨⟨w.count,p,h0,h1,z⟩, fun x y d => ?_⟩
  let e' := cutEncoders S T e
  change q * ∑ i, p i * test e' x y d (z i).amp = _
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, show q * p i = w.p i * energy (u i) from mul_div_cancel₀ _ hq.ne',
    mul_assoc, test_mask]
  apply congrArg (w.p i * ·)
  have he := test_scale e' x y d (z i).amp (Real.sqrt (energy (u i)) : ℂ)
  rw [← hz i, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (energy_nonneg _)] at he
  exact he.symm

end
end Compression
end QuantumCDS
end


-- Quantum/Gentle.lean

section

namespace QuantumCDS

namespace Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable (S : Finset L) (T : Finset R) (w : Source L R) (e : Encoders n L R X Y U V)

private theorem test_abs (x y : Word n) (d : Decoder (U × V)) (v u : L → R → ℂ)
    {t : ℝ} (ht : 0 < t) (hv : energy v ≤ 1) (hu : energy u ≤ 1) :
    t * |test e x y d v - test e x y d u| ≤ t ^ 2 + energy (v - u) := by
  have h₁ := test_diff e x y d v u ht
  have h₂ := test_diff e x y d u v ht
  have rev : energy (u - v) = energy (v - u) := by
    unfold energy
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      congrArg (· ^ 2) (norm_sub_rev _ _)
  rw [rev] at h₂
  rw [← abs_of_pos ht, ← abs_mul, mul_sub, abs_sub_le_iff, abs_of_pos ht]
  rw [← mul_sub, ← mul_sub]
  exact ⟨h₁.trans (add_le_add_left (mul_le_of_le_one_right (sq_nonneg t) hv) _),
    h₂.trans (add_le_add_left (mul_le_of_le_one_right (sq_nonneg t) hu) _)⟩

variable [DecidableEq L] [DecidableEq R] {t : ℝ}

private theorem projected_abs (x y : Word n) (d : Decoder (U × V))
    (ht : 0 < t) (hl : loss S T w ≤ t ^ 2) :
    |recover w e x y d - projected S T w e x y d| ≤ 2 * t := by
  let f := test e x y d
  change |(∑ i, w.p i * f (w.state i).amp) - (∑ i, w.p i * f (mask S T (w.state i).amp))| ≤ _
  rw [← sum_sub_distrib]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ t * ∑ i, |w.p i * f (w.state i).amp - w.p i * f (mask S T (w.state i).amp)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht.le
    _ ≤ ∑ i, w.p i * (t ^ 2 + energy ((w.state i).amp - mask S T (w.state i).amp)) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (w.nonneg i), mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
      have h := (split_energy S T (w.state i).amp).trans (w.state i).normalized
      exact test_abs e x y d _ _ ht (w.state i).normalized.le
        (le_trans (le_add_of_nonneg_left (energy_nonneg _)) h.le)
    _ = t ^ 2 + loss S T w := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, w.total, one_mul, loss]
    _ ≤ _ := by linarith only [hl]

omit [DecidableEq L] [DecidableEq R] in
private theorem optimal_le_add {e' : Encoders n A B X Y U V} {w' : Source A B}
    (x y : Word n)
    (h : ∀ d, recover w e x y d - recover w' e' x y d ≤ t) :
    optimal w e x y - optimal w' e' x y ≤ t := by
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
  rintro _ ⟨d,rfl⟩
  exact (sub_le_iff_le_add.mp (h d)).trans (add_le_add_right
    (recover_le_optimal w' e' x y d) _)

theorem cut_optimal_close (hs : S.Nonempty) (ht : T.Nonempty)
    (ht0 : 0 < t) (ht1 : t < 1) (hl : loss S T w ≤ t ^ 2) :
    ∃ z : Source S T, ∀ x y, |optimal w e x y - optimal z (cutEncoders S T e) x y| ≤
      3 * t := by
  have hlt : loss S T w ≤ t := by nlinarith
  obtain ⟨z,hz⟩ := normalized_source S T w e hs ht (hlt.trans_lt ht1)
  let e' := cutEncoders S T e
  refine ⟨z,fun x y => ?_⟩
  have h (d : Decoder (U × V)) :
      |recover w e x y d - recover z e' x y d| ≤ 3 * t := by
    have hc := projected_abs S T w e x y d ht0 hl
    have hm := recover_mem z e' x y d
    have hh := hz x y d
    have hl0 := loss_nonneg S T w
    have hx : 0 ≤ loss S T w * recover z e' x y d := mul_nonneg hl0 hm.1
    have hy : loss S T w * recover z e' x y d ≤ t :=
      (mul_le_of_le_one_right hl0 hm.2).trans hlt
    change (1 - loss S T w) * recover z e' x y d = _ at hh
    rw [abs_sub_le_iff] at hc ⊢
    constructor <;> linarith only [hc.1,hc.2,hh,hx,hy,ht0]
  exact abs_sub_le_iff.mpr ⟨optimal_le_add w e (w' := z) (e' := e') x y
    (fun d => (abs_sub_le_iff.mp (h d)).1),
    optimal_le_add z e' (w' := w) (e' := e) x y (fun d => (abs_sub_le_iff.mp (h d)).2)⟩

end
end Compression
end QuantumCDS
end


-- Quantum/Reduction.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem mean_mono {f g : Word n → Word n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => h x y)
    (by positivity)

@[simp] theorem mean_const (n : ℕ) (c : ℝ) :
    mean (fun (_ _ : Word n) => c) = c := by
  unfold mean
  simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity), show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

end
end QuantumCDS
end


-- Quantum/Dimension.lean

section

namespace QuantumCDS

open Finset Compression

open scoped ComplexOrder

noncomputable section

theorem bias_lipschitz {n : ℕ} {f g : Word n → Word n → ℝ} {t : ℝ}
    (h : ∀ x y, |f x y - g x y| ≤ t) : |bias f - bias g| ≤ t := by
  have cmp (a b : Word n → Word n → ℝ) (hab : ∀ x y, |a x y - b x y| ≤ t) :
      bias a - bias b ≤ t := by
    let d := fun x y => (if ip x y then -a x y else a x y) -
      (if ip x y then -b x y else b x y)
    have he : bias a - bias b = mean d := by
      unfold bias mean d
      rw [← sub_div, ← sum_sub_distrib]
      simp only [sum_sub_distrib]
    rw [he, ← mean_const n t]
    apply mean_mono
    intro x y
    have hh := abs_sub_le_iff.mp (hab x y)
    unfold d
    split <;> linarith only [hh.1, hh.2]
  exact abs_sub_le_iff.mpr ⟨cmp f g h, cmp g f (fun x y => by
    rw [abs_sub_comm]; exact h x y)⟩

set_option maxHeartbeats 600000 in
/-- The same common Walsh lower bound holds with the entropy of the
smaller marginal in place of its log dimension. -/
theorem local_of_dimension (hd : DimensionBound) : LocalBound := by
  intro g hg
  let t := min (g / 6) (1 / 2)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht2 : 3 * t ≤ g / 2 := by linarith only [show t ≤ g / 6 from min_le_left _ _]
  let β := t ^ 2 / 2
  have hb : 0 < β := by unfold β; positivity
  have hb1 : β < 1 := by unfold β; nlinarith
  obtain ⟨c,hc,m,H⟩ := hd (g/2) (by positivity)
  refine ⟨c * β, mul_pos hc hb, m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  let S := retained (left_psd w) β
  let T := retained (right_psd w) β
  let e' := adapt e (unitIso (left_psd w).isHermitian.eigenvectorUnitary)
    (unitIso (right_psd w).isHermitian.eigenvectorUnitary)
  have hs : S.Nonempty := retained_nonempty (left_psd w) (left_trace w) hb hb1
  have hr : T.Nonempty := retained_nonempty (right_psd w) (right_trace w) hb hb1
  have hl : Compression.loss S T (diagonalize w) ≤ t ^ 2 := by
    refine (loss_diagonalize w hb).trans ?_
    unfold β
    linarith
  obtain ⟨z,hz⟩ := cut_optimal_close S T (diagonalize w) e' hs hr ht ht1 hl
  have he : optimal (diagonalize w) e' = optimal w e := rotate_optimal w e _ _
  rw [he] at hz
  have hgap : g / 2 ≤ |bias (optimal z (cutEncoders S T e'))| := by
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans (bias_lipschitz hz)
    linarith only [h,hdiff,ht2]
  obtain ⟨hdim,hcst⟩ := H n hn S T X Y U V z (cutEncoders S T e') hgap
  simp only [Fintype.card_coe] at hdim
  have hleft := (hdim.trans (min_le_left _ _)).trans
    (retained_log_card (left_psd w) (left_trace w) hb hb1)
  have hright := (hdim.trans (min_le_right _ _)).trans
    (retained_log_card (right_psd w) (right_trace w) hb hb1)
  rw [mul_right_comm c β]
  exact ⟨le_min ((le_div_iff₀ hb).mp hleft) ((le_div_iff₀ hb).mp hright),
    (mul_le_of_le_one_right (by positivity) hb1.le).trans hcst⟩

end
end QuantumCDS
end


-- Quantum/ProjectionSample.lean

section

namespace QuantumCDS.Projection

open Finset

open scoped BigOperators

variable {Ω T : Type} [Fintype Ω] [Nonempty Ω] [Fintype T]

private theorem mgf (z : Ω → ℝ) (hz : 𝔼 s, z s = 0)
    (hv : (𝔼 s, z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (𝔼 s, Real.exp (t * z s)) ≤ Real.exp (3 * t^2) := by
  calc
    _ ≤ 𝔼 s, (1 + t * z s + t^2 * z s ^ 2) := by
      refine expect_le_expect fun s _ => ?_
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb s))).2
      linarith
    _ = 1 + t^2 * (𝔼 s, z s ^ 2) := by
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
        Fintype.expect_const, hz, mul_zero, add_zero]
    _ ≤ 3*t^2 + 1 := by linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
    _ ≤ _ := Real.add_one_le_exp _

private theorem product_mgf (m : ℕ) (z : Ω → ℝ) (hz : 𝔼 s, z s = 0)
    (hv : (𝔼 s, z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (𝔼 p : Fin m → Ω, Real.exp (t * ∑ i, z (p i))) ≤ Real.exp (m * (3*t^2)) := by
  have hh := pow_le_pow_left₀
    (expect_nonneg fun s _ => Real.exp_nonneg (t * z s)) (mgf z hz hv hb) m
  rw [expect_pow, Fintype.piFinset_univ] at hh
  simp only [mul_sum, Real.exp_sum, Real.exp_nat_mul]
  exact hh

theorem finite_sample (z : T → Ω → ℝ)
    (hz : ∀ j, (𝔼 s, z j s) = 0) (hv : ∀ j, (𝔼 s, z j s ^ 2) ≤ 3)
    {t : ℝ} (ht : 0 < t) (hb : ∀ j s, |t * z j s| ≤ 1)
    {m : ℕ} (hm : 0 < m) (hmul : Real.log (2 + (Fintype.card T : ℝ)) ≤ m * (9*t^2)) :
    ∃ p : Fin m → Ω, ∀ j, (𝔼 i, z j (p i)) ≤ 12*t := by
  let F (p : Fin m → Ω) (j : T) := Real.exp (t * ∑ i, z j (p i))
  have hav : (𝔼 p, ∑ j, F p j) ≤ (Fintype.card T : ℝ) * Real.exp (m * (3*t^2)) := by
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _ : T, Real.exp (m * (3*t^2)) :=
        sum_le_sum fun j _ => product_mgf m (z j) (hz j) (hv j) (hb j)
      _ = _ := by simp
  obtain ⟨p, _, hp⟩ := exists_le_of_expect_le univ_nonempty hav
  refine ⟨p, fun j => ?_⟩
  have hc : (Fintype.card T : ℝ) ≤ Real.exp (m * (9*t^2)) := by
    calc
      _ ≤ 2 + (Fintype.card T : ℝ) := le_add_of_nonneg_left (by norm_num)
      _ = Real.exp (Real.log (2 + (Fintype.card T : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hmul
  have hl : F p j ≤ Real.exp (m * (9*t^2) + m * (3*t^2)) := by
    rw [Real.exp_add]
    exact (single_le_sum (f := F p) (fun _ _ => Real.exp_nonneg _) (mem_univ j)).trans
      (hp.trans (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)))
  have hx := Real.exp_le_exp.mp hl
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  linarith

end Projection
end QuantumCDS
end


-- Quantum/MessageBudget.lean

section

namespace QuantumCDS

namespace Message

private theorem log_entries (n : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Real.log (2 + 4*((2:ℝ)^n * D)^2) ≤ 6*(n+2)*D := by
  have hD' : 0 < D := by linarith
  have h1 : 1 ≤ ((2:ℝ)^n * D)^2 := by
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD)
  calc
    _ ≤ Real.log (6 * ((2:ℝ)^n * D)^2) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 6 + 2 * (n * Real.log 2 + Real.log D) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) hD'.ne', Real.log_pow]
      norm_num
    _ ≤ _ := by
      have hn : (0:ℝ) ≤ n := by positivity
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by norm_num : (0:ℝ) < 2)) hn
      nlinarith [Real.log_le_sub_one_of_pos hD',
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem log_rank (n : ℕ) {D ξ r : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξ1 : ξ < 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1 + 256 * Real.log (2 + 4*((2:ℝ)^n * D)^2) / (ξ/D^2)^2) :
    Real.logb 2 (1+r) ≤ 64*(Real.logb 2 D + Real.logb 2 ((n:ℝ)+2) + Real.logb 2 (1/ξ)) := by
  have hD' : 0 < D := by linarith
  have hi : 1 ≤ 1/ξ := (le_div_iff₀ hξ).mpr (by linarith)
  have hn : (2:ℝ) ≤ n+2 := by simp
  have hproduct : 1 ≤ (n+2) * D^5 * (1/ξ)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)) (one_le_pow₀ hi)
  have hbound : 1 + r ≤ 2^11 * (n+2) * D^5 * (1/ξ)^2 := by
    calc
      _ ≤ 1 + (1 + 256 * (6*(n+2)*D) / (ξ/D^2)^2) := by
        refine add_le_add_right (hr'.trans ?_) _
        gcongr
        exact log_entries n hD
      _ = 2 + 1536 * ((n+2) * D^5 * (1/ξ)^2) := by field_simp; ring
      _ ≤ _ := by linarith
  have hb : (1:ℝ) < 2 := by norm_num
  have hlog := Real.logb_le_logb_of_le hb (by positivity) hbound
  have hself := Real.logb_self_eq_one hb
  have hlogn := Real.logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2) hn
  rw [hself] at hlogn
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, hself] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith [Real.logb_nonneg hb hD, Real.logb_nonneg hb hi]

theorem log_dim (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    Real.logb 2 (Fintype.card ((Q × U) × V)) = 1 + communication U V := by
  have hu : 0 < (Fintype.card U : ℝ) := by positivity
  have hv : 0 < (Fintype.card V : ℝ) := by positivity
  simp only [communication, Q, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [Real.logb_mul (by positivity) hv.ne', Real.logb_mul (by norm_num) hu.ne',
    Real.logb_self_eq_one (by norm_num), add_assoc]

theorem dim_le (n : ℕ) (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    (Fintype.card ((Q × U) × V) : ℝ) ≤ (2:ℝ)^(64*budget n (communication U V)) := by
  have hb : (1:ℝ) < 2 := by norm_num
  apply (Real.logb_le_iff_le_rpow hb (by positivity)).mp
  unfold budget
  rw [← log_dim]
  have hD : 1 ≤ (Fintype.card ((Q × U) × V) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ((Q × U) × V))
  linarith [Real.logb_nonneg hb hD, Real.logb_nonneg hb
    (by linarith [(by positivity : (0:ℝ) ≤ n)] : 1 ≤ (n:ℝ)+2)]

end Message
end QuantumCDS
end


-- Quantum/Output.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

open Matrix

open scoped ComplexOrder

namespace Output

abbrev D (U V : Type) := (Q × U) × V

def gram (z : A → ℂ) : Matrix A A ℂ := vecMulVec z (star z)

def unpack (v : Wave X (U × V)) (i : X) (p : D U V) := v p.1.1 i (p.1.2,p.2)

variable (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n)

theorem expand :
    output w e x y =
      ∑ i, w.p i • ∑ t, gram (unpack (e.wave (w.state i) x y) t) := by
  ext i j
  simp only [output, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, gram,
    vecMulVec_apply, Pi.star_apply, unpack]

theorem gram_trace (v : Wave X (U × V)) :
    (∑ i, gram (unpack v i)).trace = (mass v : ℂ) := by
  rw [trace_sum]
  simp only [gram, trace_vecMulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, mass, Complex.ofReal_sum]
  conv_rhs => rw [sum_comm]
  simp only [D, Fintype.sum_prod_type, unpack]

def contraction (d : Decoder (U × V)) (M : Matrix (D U V) (D U V) ℂ) : ℂ :=
  ∑ j : d.Env, ∑ s : Q, ∑ u : U × V, ∑ t : Q, ∑ v : U × V,
    d.op.amp (s,j) u * M ((s,u.1),u.2) ((t,v.1),v.2) * star (d.op.amp (t,j) v)

variable (d : Decoder (U × V))

theorem contraction_sum (f : A → Matrix (D U V) (D U V) ℂ) :
    contraction d (∑ i, f i) = ∑ i, contraction d (f i) := by
  unfold contraction
  simp only [Matrix.sum_apply, mul_sum, sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext j; rw [sum_comm]
    arg 2; ext s; rw [sum_comm]
    arg 2; ext u; rw [sum_comm]
    arg 2; ext t; rw [sum_comm]

theorem contraction_smul (c : ℝ) (M : Matrix (D U V) (D U V) ℂ) :
    contraction d (c • M) = (c : ℂ) * contraction d M := by
  simp only [contraction, Matrix.smul_apply, Complex.real_smul, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype X] in
theorem contraction_gram (v : Wave X (U × V)) (i : X) :
    contraction d (gram (unpack v i)) =
      ((∑ j : d.Env, ‖∑ s, ∑ u, d.op.amp (s,j) u * v s i u‖ ^ 2 : ℝ) : ℂ) := by
  rw [contraction, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [star_sum, star_mul, mul_sum, gram, vecMulVec_apply, Pi.star_apply, unpack]
  refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
  ring

end Output

open Output

variable (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n)

theorem output_density : density (output w e x y) := by
  rw [expand]
  constructor
  · exact posSemidef_sum _ fun i _ =>
      (posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _).smul (w.nonneg i)
  · rw [trace_sum]
    simp only [trace_smul, gram_trace, Encoders.wave, encode_mass, Complex.ofReal_one,
      Complex.real_smul, mul_one, ← Complex.ofReal_sum, w.total]

theorem response_eq (d : Decoder (U × V)) :
    response (output w e x y) d = recover w e x y d := by
  change (contraction d (output w e x y)).re / 2 = _
  rw [expand]
  simp only [contraction_sum, contraction_smul, contraction_gram, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, recover, score, ← mul_div_assoc, ← sum_div]

theorem best_eq : best (output w e x y) = optimal w e x y := by
  rw [best, optimal, show response (output w e x y) = recover w e x y from funext (response_eq w e x y)]

end
end QuantumCDS
end


-- Quantum/OutputRank.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

namespace Output

def effect (f g : X → L → ℂ) (i j : L) : ℂ :=
  ∑ t, f t i * star (g t j)

def aSlice (e : Encoders n L R X Y U V) (x : Word n) (i : Q × U) (t : X) (l : L) : ℂ :=
  (e.a x).amp (i.1,t,i.2) l

def bSlice (e : Encoders n L R X Y U V) (y : Word n) (k : V) (z : Y) (r : R) : ℂ :=
  (e.b y).amp (z,k) r

def alice (e : Encoders n L R X Y U V) (x : Word n) (i j : Q × U) :=
  effect (aSlice e x i) (aSlice e x j)

def bob (e : Encoders n L R X Y U V) (y : Word n) (k l : V) :=
  effect (bSlice e y k) (bSlice e y l)

variable (w : Source L R) (e : Encoders n L R X Y U V)
  (x y : Word n) (i j : Q × U) (k l : V)

theorem component (z : Pure L R) :
    (∑ t, e.wave z x y i.1 t (i.2,k) * star (e.wave z x y j.1 t (j.2,l))) =
    ∑ r, ∑ m, (∑ j', alice e x i j j' m * z.amp j' r) *
      (∑ t, bob e y k l r t * star (z.amp m t)) := by
  rw [Fintype.sum_prod_type]
  simp only [Encoders.wave, encode, star_sum, star_mul, mul_sum, sum_mul,
    alice, bob, effect, aSlice, bSlice]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext b; rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
    arg 2; ext t; rw [sum_comm]
    arg 2; ext l; rw [sum_comm]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
    arg 2; ext t; rw [sum_comm]
    arg 2; ext b; rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem entry :
    output w e x y (i,k) (j,l) =
    ∑ h, (w.p h : ℂ) * ∑ r, ∑ m, (∑ j', alice e x i j j' m * (w.state h).amp j' r) *
      (∑ t, bob e y k l r t * star ((w.state h).amp m t)) := by
  exact sum_congr rfl fun h _ => congrArg ((w.p h : ℂ) * ·) (component e x y i j k l _)

omit [Fintype A] [Fintype B] in
theorem from_index {M : Table n A B} (u : Word n → A → A → L → L → ℂ)
    (v : Word n → B → B → L → L → ℂ)
    (he : ∀ x y i j k l, M x y (i,k) (j,l) = ∑ p, ∑ q, u x i j p q * v y k l p q) :
    HasRank M (Fintype.card L ^ 2) := by
  let e := Fintype.equivFinOfCardEq (α := L × L)
    (by rw [Fintype.card_prod, sq] : Fintype.card (L × L) = Fintype.card L ^ 2)
  refine ⟨fun x i j t => u x i j (e.symm t).1 (e.symm t).2,
          fun y k l t => v y k l (e.symm t).1 (e.symm t).2, ?_⟩
  intro x y i j k l
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, he]
  simp

end Output
end
end QuantumCDS
end


-- Quantum/OutputVectors.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

namespace Output

def Contractive (f : X → L → ℂ) : Prop :=
  ∀ v : L → ℂ, (∑ x, ‖∑ l, f x l * v l‖ ^ 2) ≤ ∑ l, ‖v l‖ ^ 2

theorem Contractive.adjoint {f : X → L → ℂ} (hf : Contractive f) :
    Contractive (fun l x => star (f x l)) := by
  intro v
  let z := fun l => ∑ x, star (f x l) * v x
  let u := fun x => ∑ l, f x l * z l
  have he : (∑ l, ‖z l‖ ^ 2 : ℝ) = (∑ x, u x * star (v x)).re := by
    suffices h : ((∑ l, ‖z l‖ ^ 2 : ℝ) : ℂ) = ∑ x, u x * star (v x) by
      exact (congrArg Complex.re h)
    rw [Complex.ofReal_sum]
    simp only [u, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def]
    conv_lhs => rhs; unfold z; rw [star_sum]
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [star_mul, star_star]; ring
  have h0 : 0 ≤ ∑ x, ‖u x - v x‖ ^ 2 := by positivity
  simp only [Complex.sq_norm, Complex.normSq_sub] at h0
  simp only [Complex.normSq_eq_norm_sq,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← Complex.star_def] at h0
  have h1 : (∑ x, ‖u x‖ ^ 2) ≤ ∑ l, ‖z l‖ ^ 2 := hf z
  change (∑ l, ‖z l‖ ^ 2) ≤ _
  linarith only [h1,h0,he]

theorem Contractive.coefficient {f g : X → L → ℂ} (hf : Contractive f) (hg : Contractive g)
    (v : L → ℂ) : (∑ j, ‖∑ i, effect f g i j * v i‖ ^ 2) ≤ ∑ i, ‖v i‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) ((hg.adjoint (fun x => ∑ i, f x i * v i)).trans (hf v))
  refine sum_congr rfl fun j _ => ?_
  simp only [effect, mul_sum, sum_mul]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

variable (w : Source L R) (e : Encoders n L R X Y U V)

theorem a_contract (x : Word n) (i : Q × U) : Contractive (aSlice e x i) := by
  intro v
  have h := (e.a x).preserves v
  rw [Fintype.sum_prod_type] at h
  refine le_trans ?_ h.le
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i.1))
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => single_le_sum
    (f := fun z => ‖∑ l, (e.a x).amp (i.1,t,z) l * v l‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ i.2)

theorem b_contract (y : Word n) (k : V) : Contractive (bSlice e y k) := by
  intro v
  have h := (e.b y).preserves v
  rw [Fintype.sum_prod_type] at h
  exact le_trans (sum_le_sum fun z _ => single_le_sum
    (f := fun t => ‖∑ r, (e.b y).amp (z,t) r * v r‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ k)) h.le

def leftVec (x : Word n) (i j : Q × U) (t : Fin w.count × R × L) : ℂ :=
  (Real.sqrt (w.p t.1) : ℂ) * ∑ l, alice e x i j l t.2.2 * (w.state t.1).amp l t.2.1

def rightVec (y : Word n) (k l : V) (t : Fin w.count × R × L) : ℂ :=
  (Real.sqrt (w.p t.1) : ℂ) * ∑ r, bob e y k l t.2.1 r * star ((w.state t.1).amp t.2.2 r)

theorem left_bound (x : Word n) (i j : Q × U) :
    (∑ t, ‖leftVec w e x i j t‖ ^ 2) ≤ 1 := by
  simp only [Fintype.sum_prod_type, leftVec, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (w.nonneg _), ← mul_sum]
  rw [← w.total]
  refine sum_le_sum fun h _ => ?_
  refine mul_le_of_le_one_right (w.nonneg h) ?_
  rw [← (w.state h).normalized]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun r _ =>
    (a_contract e x i).coefficient (a_contract e x j) (fun u => (w.state h).amp u r)

theorem right_bound (y : Word n) (k l : V) :
    (∑ t, ‖rightVec w e y k l t‖ ^ 2) ≤ 1 := by
  simp only [Fintype.sum_prod_type, rightVec, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (w.nonneg _), ← mul_sum]
  rw [← w.total]
  refine sum_le_sum fun h _ => ?_
  refine mul_le_of_le_one_right (w.nonneg h) ?_
  rw [sum_comm, ← (w.state h).normalized]
  refine sum_le_sum fun m _ => ?_
  refine le_trans (le_of_eq ?_) ((b_contract e y l).coefficient (b_contract e y k) ((w.state h).amp m))
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => arg 1; rw [← norm_star]
  simp only [effect, bob, star_sum, star_mul, star_star]
  congr 2
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_comm]

end Output

theorem output_vectors (w : Source L R) (e : Encoders n L R X Y U V) :
    ∃ (K : Type) (_ : Fintype K) (a : Word n → (Q × U) → (Q × U) → K → ℂ)
      (b : Word n → V → V → K → ℂ),
      (∀ x i j, ∑ t, ‖a x i j t‖ ^ 2 ≤ 1) ∧ (∀ y k l, ∑ t, ‖b y k l t‖ ^ 2 ≤ 1) ∧
      ∀ x y i j k l, output w e x y (i,k) (j,l) = ∑ t, a x i j t * b y k l t := by
  refine ⟨_, inferInstance, Output.leftVec w e, Output.rightVec w e, Output.left_bound w e,
    Output.right_bound w e, ?_⟩
  intro x y i j k l
  rw [Output.entry]
  simp only [Fintype.sum_prod_type, Output.leftVec, Output.rightVec]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (w.nonneg h)]

end
end QuantumCDS
end


-- Quantum/ProjectionSigns.lean

section

namespace QuantumCDS.Projection

open Finset

open scoped BigOperators ComplexConjugate

noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]

def signs (u : K → ℂ) (s : Finset K) (σ : K → Bool) : ℂ :=
  ∑ i ∈ s, if σ i then u i else -u i

private def flip (i : K) (σ : K → Bool) : K → Bool :=
  fun k => if i = k then !σ k else σ k

omit [Fintype K] in
private theorem flip_twice (i : K) (σ : K → Bool) : flip i (flip i σ) = σ := by
  funext k
  by_cases h : i = k <;> simp [flip,h]

private theorem pair_average {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
    (i : K) (f : (K → Bool) → E) :
    (𝔼 σ, (f σ + f (flip i σ))) = (𝔼 σ, f σ) + (𝔼 σ, f σ) := by
  let e : Equiv.Perm (K → Bool) := ⟨flip i, flip i, flip_twice i, flip_twice i⟩
  rw [expect_add_distrib]
  exact congrArg ((𝔼 σ, f σ) + ·) (Fintype.expect_equiv e (fun σ => f (flip i σ)) f (fun _ => rfl))

omit [Fintype K] in
private theorem signs_pair (u : K → ℂ) {s : Finset K} {i : K} (hi : i ∉ s) (σ : K → Bool) :
    signs u (insert i s) σ =
      (signs u s σ + if σ i then u i else -u i) ∧
    signs u (insert i s) (flip i σ) =
      (signs u s σ - if σ i then u i else -u i) := by
  have he : signs u s (flip i σ) = signs u s σ := by
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [flip, hij]
  have h (τ : K → Bool) : signs u (insert i s) τ =
      signs u s τ + if τ i then u i else -u i := by
    rw [signs, sum_insert hi, add_comm, signs]
  rw [h, h, he]
  cases hs : σ i <;> simp [flip, hs, sub_eq_add_neg]

theorem signs_bilinear (u v : K → ℂ) (s : Finset K) :
    (𝔼 σ, signs u s σ * signs v s σ) = ∑ i ∈ s, u i * v i := by
  induction s using Finset.induction_on with
  | empty => simp [signs]
  | @insert i s hi ih =>
    have h := pair_average i (fun σ => signs u (insert i s) σ * signs v (insert i s) σ)
    have pair (σ : K → Bool) :
        signs u (insert i s) σ * signs v (insert i s) σ +
        signs u (insert i s) (flip i σ) * signs v (insert i s) (flip i σ) =
        2 * (u i * v i + signs u s σ * signs v s σ) := by
      rw [(signs_pair u hi σ).1, (signs_pair v hi σ).1,
          (signs_pair u hi σ).2, (signs_pair v hi σ).2]
      cases σ i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    simp only [pair, ← mul_expect, expect_add_distrib, Fintype.expect_const, ih] at h
    rw [sum_insert hi]
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    rw [h, two_mul]

private theorem norm_pair (x y : ℂ) :
    ‖x+y‖ ^ 2 + ‖x-y‖ ^ 2 = 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem signs_second (u : K → ℂ) (s : Finset K) :
    (𝔼 σ, ‖signs u s σ‖ ^ 2) = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signs]
  | @insert i s hi ih =>
    have h := pair_average i (fun σ => ‖signs u (insert i s) σ‖ ^ 2)
    have pair (σ : K → Bool) :
        ‖signs u (insert i s) σ‖ ^ 2 + ‖signs u (insert i s) (flip i σ)‖ ^ 2 =
        2 * (‖u i‖ ^ 2 + ‖signs u s σ‖ ^ 2) := by
      rw [(signs_pair u hi σ).1, (signs_pair u hi σ).2, norm_pair]
      cases σ i <;> simp
    simp only [pair, ← mul_expect, expect_add_distrib, Fintype.expect_const, ih] at h
    rw [sum_insert hi]
    linarith

private theorem fourth_pair (x y : ℂ) :
    ‖x+y‖ ^ 4 + ‖x-y‖ ^ 4 ≤
      2 * (‖y‖ ^ 4 + 6 * ‖y‖ ^ 2 * ‖x‖ ^ 2 + ‖x‖ ^ 4) := by
  have h := sq_le_sq.mpr ((Complex.abs_re_le_norm (x * conj y)).trans_eq
    (abs_of_nonneg (norm_nonneg _)).symm)
  rw [norm_mul, Complex.norm_conj] at h
  rw [pow_mul ‖x+y‖ 2 2, pow_mul ‖x-y‖ 2 2, Complex.sq_norm,
    Complex.sq_norm (x-y), Complex.normSq_add, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  linarith

theorem signs_fourth (u : K → ℂ) (s : Finset K) :
    (𝔼 σ, ‖signs u s σ‖ ^ 4) ≤ 3 * (∑ i ∈ s, ‖u i‖ ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signs]
  | @insert i s hi ih =>
    have h :
        (𝔼 σ, (‖signs u (insert i s) σ‖ ^ 4 + ‖signs u (insert i s) (flip i σ)‖ ^ 4)) ≤
        (𝔼 σ, 2 * (‖u i‖ ^ 4 + 6 * ‖u i‖ ^ 2 * ‖signs u s σ‖ ^ 2 + ‖signs u s σ‖ ^ 4)) := by
      refine expect_le_expect fun σ _ => ?_
      rw [(signs_pair u hi σ).1, (signs_pair u hi σ).2]
      apply le_trans (fourth_pair _ _)
      cases σ i <;> simp
    rw [pair_average i (fun σ => ‖signs u (insert i s) σ‖ ^ 4)] at h
    simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, signs_second] at h
    rw [sum_insert hi]
    linarith [sq_nonneg (‖u i‖ ^ 2)]

end
end Projection
end QuantumCDS
end


-- Quantum/ProjectionClip.lean

section

namespace QuantumCDS.Projection

open Finset

open scoped BigOperators

noncomputable section

def clip (T : ℝ) (x : ℂ) : ℂ := if ‖x‖ ^ 2 ≤ T then x else 0

variable {T : ℝ}

private theorem clip_le (hT : 0 ≤ T) (x : ℂ) : ‖clip T x‖ ^ 2 ≤ T := by
  unfold clip
  split
  · assumption
  · simpa

theorem clip_bound (hT : 0 ≤ T) (x y : ℂ) : ‖clip T x * clip T y‖ ≤ T := by
  rw [norm_mul]
  nlinarith [clip_le hT x, clip_le hT y, sq_nonneg (‖clip T x‖ - ‖clip T y‖)]

private theorem clip_sq (T : ℝ) (x y : ℂ) :
    2 * ‖clip T x * clip T y‖ ^ 2 ≤ ‖x‖ ^ 4 + ‖y‖ ^ 4 := by
  unfold clip
  split_ifs <;> simp only [norm_mul, norm_zero] <;>
    nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2), sq_nonneg (‖x‖ ^ 2), sq_nonneg (‖y‖ ^ 2)]

private theorem clip_loss (x y : ℂ) :
    T * ‖x*y - clip T x * clip T y‖ ≤ ‖x‖ ^ 4 + ‖y‖ ^ 4 := by
  by_cases hh : ‖x‖ ^ 2 ≤ T ∧ ‖y‖ ^ 2 ≤ T
  · simp only [clip, hh.1, hh.2, ↓reduceIte, sub_self, norm_zero, mul_zero]
    positivity
  have he : clip T x * clip T y = 0 := by
    by_cases h : ‖x‖ ^ 2 ≤ T
    · simp [clip, show ¬ ‖y‖ ^ 2 ≤ T from fun hy => hh ⟨h,hy⟩]
    · simp [clip,h]
  rw [he, sub_zero, norm_mul]
  let M := max ‖x‖ ‖y‖
  have hx : ‖x‖ ≤ M := le_max_left _ _
  have hy : ‖y‖ ≤ M := le_max_right _ _
  have hm := (norm_nonneg _).trans hx
  have ht : T ≤ M^2 := by
    by_contra! h
    exact hh ⟨(pow_le_pow_left₀ (norm_nonneg _) hx 2).trans h.le,
      (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans h.le⟩
  calc
    _ ≤ M^2 * (M*M) := mul_le_mul ht
      (mul_le_mul hx hy (norm_nonneg _) hm) (by positivity) (sq_nonneg _)
    _ = M^4 := by ring
    _ ≤ _ := by
      unfold M
      rcases le_total ‖x‖ ‖y‖ with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)

variable {K : Type} [Fintype K] [DecidableEq K] {u v : K → ℂ}

private theorem fourth_sum (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1) :
    (𝔼 σ, (‖signs u univ σ‖ ^ 4 + ‖signs v univ σ‖ ^ 4)) ≤ 6 := by
  rw [expect_add_distrib]
  apply le_trans (add_le_add (signs_fourth u univ) (signs_fourth v univ))
  have hu' := pow_le_pow_left₀ (by positivity : 0 ≤ ∑ k, ‖u k‖ ^ 2) hu 2
  have hv' := pow_le_pow_left₀ (by positivity : 0 ≤ ∑ k, ‖v k‖ ^ 2) hv 2
  linarith

theorem clipped_second (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1) (T : ℝ) :
    (𝔼 σ, ‖clip T (signs u univ σ) * clip T (signs v univ σ)‖ ^ 2) ≤ 3 := by
  have h := expect_le_expect (s := univ) (fun σ _ =>
    clip_sq T (signs u univ σ) (signs v univ σ))
  rw [← mul_expect] at h
  linarith [fourth_sum hu hv]

theorem clipped_bias (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1)
    (hT : 0 ≤ T) :
    T * ‖(∑ k, u k * v k) - (𝔼 σ, clip T (signs u univ σ) * clip T (signs v univ σ))‖ ≤ 6 := by
  rw [← signs_bilinear u v univ, ← expect_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hT)
  rw [mul_expect]
  exact (expect_le_expect (fun _ _ => clip_loss _ _)).trans (fourth_sum hu hv)

end
end Projection
end QuantumCDS
end


-- Quantum/ProjectionComplex.lean

section

namespace QuantumCDS.Projection

open Finset

open scoped BigOperators

noncomputable section

variable {Ω T : Type} [Fintype Ω] [Nonempty Ω] [Fintype T]

private theorem centered_second (f : Ω → ℝ) :
    (𝔼 s, (f s - 𝔼 r, f r)^2) ≤ 𝔼 s, f s ^ 2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib,
    ← expect_mul, ← mul_expect, Fintype.expect_const]
  nlinarith [sq_nonneg (𝔼 r, f r)]

private def project (part neg : Bool) (z : ℂ) : ℝ :=
  let v := if part then z.im else z.re
  if neg then -v else v

private theorem project_abs (part neg : Bool) (z : ℂ) : |project part neg z| ≤ ‖z‖ := by
  cases part <;> cases neg <;> simp only [project, Bool.false_eq_true, ↓reduceIte, abs_neg]
  all_goals first | exact Complex.abs_re_le_norm _ | exact Complex.abs_im_le_norm _

omit [Nonempty Ω] in
private theorem project_expect (part neg : Bool) (z : Ω → ℂ) :
    (𝔼 s, project part neg (z s)) = project part neg (𝔼 s, z s) := by
  cases part <;> cases neg <;>
    simp [project, expect_neg_distrib, Complex.re_expect, Complex.im_expect]

private theorem centered_abs {a : ℝ} (ha : 0 < a) (f : Ω → ℝ) (hf : ∀ s, |f s| ≤ 12/a)
    (s : Ω) : |a/48 * (f s - 𝔼 r, f r)| ≤ 1 := by
  have hb : |𝔼 r, f r| ≤ 12/a :=
    (abs_expect_le _ f).trans (expect_le univ_nonempty fun r _ => hf r)
  rw [abs_mul, abs_of_pos (by positivity : 0 < a/48)]
  calc
    _ ≤ a/48 * (12/a + 12/a) := mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hf s) hb)) (by positivity)
    _ ≤ 1 := by field_simp; linarith

theorem sample_complex (z : T → Ω → ℂ) {a : ℝ} (ha : 0 < a)
    (hb : ∀ j s, ‖z j s‖ ≤ 12/a) (hv : ∀ j, (𝔼 s, ‖z j s‖ ^ 2) ≤ 3)
    {m : ℕ} (hm : 0 < m)
    (hmul : Real.log (2 + 4*(Fintype.card T : ℝ)) ≤ m * a^2/256) :
    ∃ p : Fin m → Ω, ∀ j, ‖(𝔼 s, z j s) - (𝔼 i, z j (p i))‖ ≤ a/2 := by
  let f (k : T × Bool × Bool) (s : Ω) := project k.2.1 k.2.2 (z k.1 s)
  let c (k : T × Bool × Bool) (s : Ω) := f k s - 𝔼 r, f k r
  have hz (k) : (𝔼 s, c k s) = 0 := by
    unfold c
    rw [expect_sub_distrib, Fintype.expect_const, sub_self]
  have hv' (k) : (𝔼 s, c k s ^ 2) ≤ 3 := by
    apply (centered_second (f k)).trans
    apply le_trans _ (hv k.1)
    exact expect_le_expect fun s _ => sq_le_sq.mpr
      ((project_abs _ _ _).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  have hb' (k) (s) : |a/48 * c k s| ≤ 1 :=
    centered_abs ha (f k) (fun r => (project_abs _ _ _).trans (hb k.1 r)) s
  have hd : Real.log (2 + (Fintype.card (T × Bool × Bool) : ℝ)) ≤ m * (9*(a/48)^2) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (Fintype.card T : ℝ) * (2 * 2) = 4 * (Fintype.card T : ℝ) by ring]
    linarith
  obtain ⟨p,hp⟩ := finite_sample c hz hv' (by positivity : 0 < a/48) hb' hm hd
  refine ⟨p, fun j => ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  have he (part neg : Bool) :
      project part neg (𝔼 i, z j (p i)) - project part neg (𝔼 s, z j s) ≤ a/4 := by
    have h := hp (j,part,neg)
    simp only [c, f, expect_sub_distrib, Fintype.expect_const] at h
    rw [project_expect part neg (fun i => z j (p i)), project_expect part neg (z j)] at h
    linarith
  have hr : |(𝔼 s, z j s).re - (𝔼 i, z j (p i)).re| ≤ a/4 := by
    have h₀ := he false false
    have h₁ := he false true
    simp only [project, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
    rw [abs_le]
    constructor <;> linarith
  have hi : |(𝔼 s, z j s).im - (𝔼 i, z j (p i)).im| ≤ a/4 := by
    have h₀ := he true false
    have h₁ := he true true
    simp only [project, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
    rw [abs_le]
    constructor <;> linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

end
end Projection
end QuantumCDS
end


-- Quantum/Projection.lean

section

namespace QuantumCDS

open Finset Projection

open scoped BigOperators

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem approx_inner_at (u : I → K → ℂ) (v : J → K → ℂ)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) (hv : ∀ j, ∑ k, ‖v j k‖ ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m)
    (hmul : Real.log (2 + 4*(Fintype.card I : ℝ)*(Fintype.card J : ℝ)) ≤ m * a^2/256) :
    ∃ (A : I → Fin m → ℂ) (B : J → Fin m → ℂ),
      ∀ i j, ‖(∑ k, u i k * v j k) - (∑ l, A i l * B j l)‖ ≤ a := by
  classical
  let z (p : I × J) (σ : K → Bool) :=
    clip (12/a) (signs (u p.1) univ σ) * clip (12/a) (signs (v p.2) univ σ)
  have hc : Real.log (2 + 4*(Fintype.card (I × J) : ℝ)) ≤ m * a^2/256 := by
    simpa only [Fintype.card_prod, Nat.cast_mul, mul_assoc] using hmul
  obtain ⟨p,hp⟩ := sample_complex z ha (fun _ _ => clip_bound (by positivity) _ _)
    (fun ij => clipped_second (hu ij.1) (hv ij.2) _) hm hc
  refine ⟨fun i l => clip (12/a) (signs (u i) univ (p l)) / m,
          fun j l => clip (12/a) (signs (v j) univ (p l)), fun i j => ?_⟩
  have he : ‖(∑ k, u i k * v j k) - (𝔼 σ, z (i,j) σ)‖ ≤ a/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 12/a)
    have h := clipped_bias (hu i) (hv j) (by positivity : 0 ≤ 12/a)
    exact h.trans_eq (by field_simp; ring)
  have he' := hp (i,j)
  rw [Fintype.expect_eq_sum_div_card (fun l => z (i,j) (p l)), Fintype.card_fin] at he'
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 σ, z (i,j) σ) _).trans
    ((add_le_add he he').trans_eq (by ring))

theorem approx_inner (u : I → K → ℂ) (v : J → K → ℂ)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) (hv : ∀ j, ∑ k, ‖v j k‖ ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) (_ha1 : a < 1) :
    ∃ (m : ℕ) (A : I → Fin m → ℂ) (B : J → Fin m → ℂ),
      (m : ℝ) ≤ 1 + 256 * Real.log (2 + 4*(Fintype.card I : ℝ)*(Fintype.card J : ℝ)) / a^2 ∧
      ∀ i j, ‖(∑ k, u i k * v j k) - (∑ l, A i l * B j l)‖ ≤ a := by
  let N := 2 + 4*(Fintype.card I : ℝ)*(Fintype.card J : ℝ)
  let m := ⌈256 * Real.log N / a^2⌉₊
  have hN : 1 < N := by
    unfold N
    exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_add_of_nonneg_right (by positivity))
  have hl := Real.log_pos hN
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmul : Real.log N ≤ m * a^2 / 256 := by
    have hc : 256 * Real.log N / a^2 ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at hc
    linarith
  obtain ⟨A,B,h⟩ := approx_inner_at u v hu hv ha hm hmul
  refine ⟨m,A,B,?_,h⟩
  rw [add_comm]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 256 * Real.log N / a^2)).le

end QuantumCDS
end


-- Quantum/Message.lean

section

namespace QuantumCDS

open Finset

variable {n : ℕ} {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] (w : Source L R) (e : Encoders n L R X Y U V)

namespace Message

include w e in
theorem nonempty : Nonempty ((Q × U) × V) := by
  by_contra h
  have : IsEmpty ((Q × U) × V) := not_nonempty_iff.mp h
  have ht := (output_density w e (fun _ => false) (fun _ => false)).2
  simp [Matrix.trace] at ht

theorem approximate [Nonempty U] [Nonempty V] [DecidableEq U] [DecidableEq V] :
    ApproxRank (output w e) 64 (budget n (communication U V)) := by
  intro ξ hξ hξ1
  let D := (Fintype.card ((Q × U) × V) : ℝ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast Fintype.card_pos (α := ((Q × U) × V))
  have hD' : 0 < D := by linarith
  have ha : 0 < ξ/D^2 := by positivity
  have ha1 : ξ/D^2 < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [one_le_pow₀ hD (n:=2)])
  obtain ⟨K,instK,a,b,hu,hv,he⟩ := output_vectors w e
  let u := fun p : Word n × (Q × U) × (Q × U) => a p.1 p.2.1 p.2.2
  let v := fun p : Word n × V × V => b p.1 p.2.1 p.2.2
  obtain ⟨r,A,B,hr,hab⟩ := approx_inner u v (fun p => hu _ _ _) (fun p => hv _ _ _) ha ha1
  let T : Table n (Q × U) V :=
    fun x y i j => ∑ t, A (x,i.1,j.1) t * B (y,i.2,j.2) t
  refine ⟨T, r, ⟨fun x i j => A (x,i,j), fun y k l => B (y,k,l), fun _ _ _ _ _ _ => rfl⟩, ?_, ?_⟩
  · have hsize : 4*(Fintype.card (Word n × (Q × U) × (Q × U)) : ℝ) *
          (Fintype.card (Word n × V × V) : ℝ) = 4*((2:ℝ)^n * D)^2 := by
      simp only [D, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hsize] at hr
    unfold budget
    rw [← log_dim]
    exact log_rank n hD hξ hξ1 (by positivity) hr
  · intro x y
    have hentry : ∀ i j, ‖(output w e x y - T x y) i j‖ ≤ ξ/D^2 := by
      rintro ⟨i,k⟩ ⟨j,l⟩
      rw [Matrix.sub_apply, he]
      exact hab (x,i,j) (y,k,l)
    refine (nuclear_of_entrywise ha.le hentry).trans_eq ?_
    change D^2 * (ξ/D^2) = ξ
    field_simp

end Message

theorem message_preparation : MessagePreparation := by
  intro η hη _
  refine ⟨64, by norm_num, ?_⟩
  intro n L R X Y U V _ _ _ _ _ _ _ _ w e
  classical
  obtain ⟨⟨_,u⟩,v⟩ := Message.nonempty w e
  have : Nonempty U := ⟨u⟩
  have : Nonempty V := ⟨v⟩
  refine ⟨U, V, inferInstance, inferInstance, inferInstance, inferInstance,
    output w e, ⟨?_, Message.approximate w e⟩, ?_⟩
  · intro x y
    exact ⟨output_density w e x y,
      density_bounded (output_density w e x y) (Message.dim_le n U V)⟩
  · intro x y
    rw [best_eq, sub_self, abs_zero]
    exact hη.le

end QuantumCDS
end


-- Quantum/FlatFrame.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

abbrev Frame (I S U X : Type) := I → S → U → X → ℂ

def energy (f : Frame I S U X) (c : I → ℂ) : ℝ :=
  ∑ s, ∑ u, ∑ x, ‖∑ i, f i s u x * c i‖ ^ 2

def Thin (f : Frame I S U X) : Prop :=
  ∀ i, ∑ s, ∑ u, ∑ x, ‖f i s u x‖ ^ 2 ≤ 1

def Consistent (f : Word n → Frame I S U X) : Prop :=
  ∀ p q c, energy (f p) c = energy (f q) c

def join (f : Frame I Q U X) (g : Frame I Unit V Y) : Wave (X × Y) (U × V) :=
  fun s x u => ∑ i, f i s u.1 x.1 * g i () u.2 x.2

def edge (f : Frame I S U X) (g : Frame I T V Y) (u : U) (x : X) : ℝ :=
  ∑ s, energy g (fun i => f i s u x)

theorem edge_symm (f : Frame I S U X) (g : Frame I T V Y) :
    (∑ u, ∑ x, edge f g u x) = ∑ v, ∑ y, edge g f v y := by
  let h := fun u x s t v y => ‖∑ i, g i t v y * f i s u x‖ ^ 2
  calc
    _ = ∑ p : U × X × S, ∑ q : T × V × Y, h p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type, edge, energy, h]
    _ = ∑ q : T × V × Y, ∑ p : U × X × S, h p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, h, edge, energy]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun x _ =>
        by simp only [mul_comm (g _ _ _ _)]

theorem join_mass (f : Frame I Q U X) (g : Frame I Unit V Y) :
    mass (join f g) = ∑ u, ∑ x, edge f g u x := by
  simp only [mass, join, Fintype.sum_prod_type, edge, energy,
    Fintype.sum_unique, mul_comm (g _ _ _ _)]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

omit [Fintype X] [Fintype U] in
theorem edge_eq (f : Frame I S U X) {g : Word n → Frame I T V Y} (hg : Consistent g)
    (p q : Word n) : edge f (g p) = edge f (g q) := by
  funext u x
  exact sum_congr rfl fun s _ => hg p q _

def turn (f : Frame I S U X) (a : Iso U A) (b : Iso X B) : Frame I S A B :=
  fun i s => pair a b (f i s)

theorem turn_energy (f : Frame I S U X) (a : Iso U A) (b : Iso X B) (c : I → ℂ) :
    energy (turn f a b) c = energy f c := by
  refine sum_congr rfl fun s _ => Eq.trans ?_ (pair_preserves a b
    (fun u x => ∑ i, f i s u x * c i))
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  simp only [turn, pair, sum_mul, mul_sum, mul_assoc]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

omit [Fintype I] in
theorem turn_thin {f : Frame I S U X} (hf : Thin f) (a : Iso U A) (b : Iso X B) :
    Thin (turn f a b) := by
  intro i
  simp only [turn, pair_preserves]
  exact hf i

theorem turn_consistent {f : Word n → Frame I S U X} (hf : Consistent f)
    (a : Word n → Iso U A) (b : Word n → Iso X B) :
    Consistent (fun p => turn (f p) (a p) (b p)) := by
  intro p q c
  rw [turn_energy, turn_energy, hf p q]

open scoped ComplexOrder

open Output

def present (v : Wave X (U × V)) := ∑ i, gram (unpack v i)

theorem present_density (v : Wave X (U × V)) (h : mass v = 1) : density (present v) := by
  refine ⟨Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [present, gram_trace, h, Complex.ofReal_one]

theorem present_response (v : Wave X (U × V)) (d : Decoder (U × V)) :
    response (present v) d = score v d := by
  change (contraction d (present v)).re / 2 = _
  simp only [present, contraction_sum, contraction_gram, ← Complex.ofReal_sum,
    Complex.ofReal_re, score]

def value (v : Wave X Y) : ℝ := sSup (Set.range (score v))

theorem present_best (v : Wave X (U × V)) : best (present v) = value v := by
  rw [best, value, show response (present v) = score v from funext (present_response v)]

end
end Flat
end QuantumCDS
end


-- Quantum/FlatPrior.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

def Full (f : Frame I S U X) := ∀ c, energy f c = ∑ i, ‖c i‖ ^ 2

theorem Full.thin {f : Frame I S U X} (hf : Full f) : Thin f := by
  classical
  intro i
  have h := hf (fun j => if j = i then 1 else 0)
  simpa [energy, apply_ite (fun x : ℂ => ‖x‖ ^ 2)] using h.le

def absorb (f : Frame L S U X) (w : Source I L) : Frame I S U (Fin w.count × X) :=
  fun i s u p => (Real.sqrt (w.p p.1) : ℂ) * ∑ l, f l s u p.2 * (w.state p.1).amp i l

theorem absorb_energy {f : Frame L S U X} (hf : Full f) (w : Source I L) (c : I → ℂ) :
    energy (absorb f w) c =
      ∑ h, w.p h * ∑ l, ‖∑ i, (w.state h).amp i l * c i‖ ^ 2 := by
  have he (s : S) (u : U) (h : Fin w.count) (x : X) :
      (∑ i, absorb f w i s u (h,x) * c i) =
        (Real.sqrt (w.p h) : ℂ) * ∑ l, f l s u x * ∑ i, (w.state h).amp i l * c i := by
    simp only [absorb, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [energy, Fintype.sum_prod_type, he, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (w.nonneg _)]
  conv_rhs =>
    arg 2; ext h
    rw [← hf (fun l => ∑ i, (w.state h).amp i l * c i), energy, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_sum]
  rw [sum_comm]

theorem absorb_thin {f : Frame L S U X} (hf : Full f) (w : Source I L) :
    Thin (absorb f w) := by
  classical
  intro i
  have h := absorb_energy hf w (fun j => if j = i then 1 else 0)
  simp [energy] at h
  rw [h, ← w.total]
  refine sum_le_sum fun t _ => mul_le_of_le_one_right (w.nonneg t) ?_
  rw [← (w.state t).normalized]
  exact single_le_sum (f := fun j => ∑ l, ‖(w.state t).amp j l‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ i)

abbrev backs (w : Source L R) : Source R L where
  count := w.count
  p := w.p
  nonneg := w.nonneg
  total := w.total
  state h := ⟨fun r l => (w.state h).amp l r, sum_comm.trans (w.state h).normalized⟩

variable (w : Source L R) (e : Encoders n L R X Y U V)

def alice (x : Word n) : Frame L Q U X := fun l s u a => (e.a x).amp (s,a,u) l

def bob (y : Word n) : Frame R Unit V Y := fun r _ v b => (e.b y).amp (b,v) r

theorem alice_full (x : Word n) : Full (alice e x) := by
  intro c
  have h := (e.a x).preserves c
  simp only [Fintype.sum_prod_type] at h
  exact Eq.trans (sum_congr rfl fun s _ => sum_comm) h

theorem bob_full (y : Word n) : Full (bob e y) := by
  intro c
  have h := (e.b y).preserves c
  simp only [Fintype.sum_prod_type] at h
  rw [energy, Fintype.sum_unique]
  exact sum_comm.trans h

theorem alice_join (x y : Word n) :
    present (join (alice e x) (absorb (bob e y) w)) = output w e x y := by
  have he (s : Q) (a : X) (h : Fin w.count) (b : Y) (u : U × V) :
      join (alice e x) (absorb (bob e y) w) s (a,h,b) u =
        (Real.sqrt (w.p h) : ℂ) * e.wave (w.state h) x y s (a,b) u := by
    simp only [join, alice, absorb, bob, Encoders.wave, encode, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  ext i j
  simp only [present, Output.gram, Output.unpack, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, output, Fintype.sum_prod_type, he, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm _ (Real.sqrt _ : ℂ), mul_mul_mul_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (w.nonneg h)]

theorem bob_join (x y : Word n) :
    present (join (absorb (alice e x) (backs w)) (bob e y)) = output w e x y := by
  have he (s : Q) (a : X) (h : Fin w.count) (b : Y) (u : U × V) :
      join (absorb (alice e x) (backs w)) (bob e y) s ((h,a),b) u =
        (Real.sqrt (w.p h) : ℂ) * e.wave (w.state h) x y s (a,b) u := by
    simp only [join, alice, absorb, bob, Encoders.wave, encode, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  ext i j
  simp only [present, Output.gram, Output.unpack, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, output, Fintype.sum_prod_type, he, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_sum]
  refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm _ (Real.sqrt _ : ℂ), mul_mul_mul_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (w.nonneg h)]

theorem present_congr (x y : Word n) (v : Wave E (U × V)) (hv : present v = output w e x y) :
    mass v = 1 ∧ value v = optimal w e x y := by
  refine ⟨?_, by rw [← present_best, hv, best_eq]⟩
  apply Complex.ofReal_injective
  rw [← Output.gram_trace, ← present, hv, (output_density w e x y).2, Complex.ofReal_one]

theorem frame_split :
    ∃ (I A B : Type) (_ : Fintype I) (_ : Fintype A) (_ : Fintype B)
      (f : Word n → Frame I Q U A) (g : Word n → Frame I Unit V B),
      Real.logb 2 (Fintype.card I) = width L R ∧
      (∀ x, Thin (f x)) ∧ (∀ y, Thin (g y)) ∧ Consistent f ∧ Consistent g ∧
      ∀ x y, mass (join (f x) (g y)) = 1 ∧ value (join (f x) (g y)) = optimal w e x y := by
  rcases le_total (Real.logb 2 (Fintype.card L)) (Real.logb 2 (Fintype.card R)) with h|h
  · refine ⟨L, X, _, inferInstance, inferInstance, inferInstance, alice e,
      fun y => absorb (bob e y) w, (min_eq_left h).symm, fun x => (alice_full e x).thin,
      fun y => absorb_thin (bob_full e y) w, ?_, ?_,
      fun x y => present_congr w e x y _ (alice_join w e x y)⟩
    · exact fun p q c => (alice_full e p c).trans (alice_full e q c).symm
    · exact fun p q c => (absorb_energy (bob_full e p) w c).trans
        (absorb_energy (bob_full e q) w c).symm
  · refine ⟨R, _, Y, inferInstance, inferInstance, inferInstance,
      fun x => absorb (alice e x) (backs w), bob e, (min_eq_right h).symm,
      fun x => absorb_thin (alice_full e x) (backs w), fun y => (bob_full e y).thin,
      ?_, ?_, fun x y => present_congr w e x y _ (bob_join w e x y)⟩
    · exact fun p q c => (absorb_energy (alice_full e p) (backs w) c).trans
        (absorb_energy (alice_full e q) (backs w) c).symm
    · exact fun p q c => (bob_full e p c).trans (bob_full e q c).symm

end
end Flat
end QuantumCDS
end


-- Quantum/FlatValue.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

open Matrix

theorem score_le_value (v : Wave X Y) (d : Decoder Y) : score v d ≤ value v := by
  apply le_csSup _ (Set.mem_range_self d)
  exact ⟨mass v, by rintro _ ⟨d',rfl⟩; exact score_le_mass _ _⟩

theorem value_le (v : Wave X Y) {a : ℝ} (h : ∀ d, score v d ≤ a) : value v ≤ a :=
  csSup_le ⟨_, Decoder.discard Y, rfl⟩ (by rintro _ ⟨d,rfl⟩; exact h d)

def process (a : Iso Y A) (b : Iso X B) (v : Wave X Y) : Wave B A :=
  fun s x y => pair a b (fun u t => v s t u) y x

theorem process_score (a : Iso Y A) (b : Iso X B) (v : Wave X Y) (d : Decoder A) :
    score (process a b v) d = score v ⟨d.Env, comp d.op a⟩ := by
  have he (j : d.Env) (x : B) :
      (∑ s, ∑ y, d.op.amp (s,j) y * process a b v s x y) =
      ∑ t, b.amp x t * ∑ s, ∑ u, (comp d.op a).amp (s,j) u * v s t u := by
    conv_rhs => simp only [mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    change (∑ y, d.op.amp (s,j) y * pair a b (fun u t => v s t u) y x) = _
    rw [← pair_comp_left, pair_swap]
    simp only [pair, mul_sum]
  simp only [score, he]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => b.preserves _

theorem process_value (a : Iso Y A) (b : Iso X B) (v : Wave X Y) :
    value (process a b v) ≤ value v := by
  apply value_le
  intro d
  rw [process_score]
  exact score_le_value _ _

def both (a : Iso U A) (b : Iso V B) : Iso (U × V) (A × B) where
  amp := fun p q => a.amp p.1 q.1 * b.amp p.2 q.2
  preserves v := by
    simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum]
    exact pair_preserves a b (fun u v' => v (u,v'))

theorem join_turn (f : Frame I Q U X) (g : Frame I Unit V Y)
    (a : Iso U A) (b : Iso V B) (r : Iso X L) (t : Iso Y R) :
    join (turn f a r) (turn g b t) = process (both a b) (both r t) (join f g) := by
  funext s x u
  simp only [process, pair, both, join, turn, Fintype.sum_prod_type, mul_sum, sum_mul]
  conv_rhs =>
    arg 2; ext i; arg 2; ext j
    arg 2; ext k; rw [sum_comm]
  conv_rhs =>
    arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_rhs => arg 2; ext i; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => arg 2; ext z; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem process_mass (a : Iso Y A) (b : Iso X B) (v : Wave X Y) :
    mass (process a b v) = mass v := by
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact pair_preserves a b (fun u t => v s t u)

omit [Fintype I] [Fintype S] in
theorem turn_inverse [DecidableEq U] [DecidableEq X] (f : Frame I S U X)
    (a : unitaryGroup U ℂ) (b : unitaryGroup X ℂ) :
    turn (turn f (unitIso a) (unitIso b)) (unitIso (star a)) (unitIso (star b)) = f := by
  funext i s
  simpa only [turn, star_star] using pair_inverse (star a) (star b) (f i s)

theorem join_turn_value [DecidableEq U] [DecidableEq X] [DecidableEq V] [DecidableEq Y]
    (f : Frame I Q U X) (g : Frame I Unit V Y) (a : unitaryGroup U ℂ)
    (b : unitaryGroup X ℂ) (r : unitaryGroup V ℂ) (t : unitaryGroup Y ℂ) :
    value (join (turn f (unitIso a) (unitIso b)) (turn g (unitIso r) (unitIso t))) =
      value (join f g) := by
  apply le_antisymm
  · rw [join_turn]
    exact process_value _ _ _
  · conv_lhs =>
      rw [← turn_inverse f a b, ← turn_inverse g r t, join_turn]
    exact process_value _ _ _

end
end Flat
end QuantumCDS
end


-- Quantum/FlatChannel.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

def channel (a : Iso U (A × T)) (v : Wave X U) : Wave (X × T) A :=
  fun s x i => ∑ u, a.amp (i,x.2) u * v s x.1 u

abbrev afterChannel (a : Iso U (A × T)) (d : Decoder A) : Decoder U where
  Env := T × d.Env
  op := {
    amp := fun p u => ∑ i, d.op.amp (p.1,p.2.2) i * a.amp (i,p.2.1) u
    preserves := by
      intro c
      have he (s : Q) (t : T) (j : d.Env) :
          (∑ u, (∑ i, d.op.amp (s,j) i * a.amp (i,t) u) * c u) =
            ∑ i, d.op.amp (s,j) i * ∑ u, a.amp (i,t) u * c u := by
        simp only [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      rw [← a.preserves c]
      simp only [Fintype.sum_prod_type, he]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← Fintype.sum_prod_type' (fun s j => ‖∑ i, d.op.amp (s,j) i *
        ∑ u, a.amp (i,t) u * c u‖ ^ 2)]
      exact d.op.preserves _
  }

theorem after_score (a : Iso U (A × T)) (v : Wave X U) (d : Decoder A) :
    score (channel a v) d = score v (afterChannel a d) := by
  simp only [score, Fintype.sum_prod_type, channel, afterChannel, mul_sum, sum_mul, mul_assoc]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  congr 2
  exact sum_congr rfl fun s _ => sum_comm

theorem channel_value (a : Iso U (A × T)) (v : Wave X U) :
    value (channel a v) ≤ value v := by
  apply value_le
  intro d
  rw [after_score]
  exact score_le_value _ _

theorem channel_mass (a : Iso U (A × T)) (v : Wave X U) : mass (channel a v) = mass v := by
  simp only [mass, channel, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
  have h := a.preserves (v s x)
  rw [Fintype.sum_prod_type] at h
  exact sum_comm.trans h

theorem transfer {v w : Wave X U} (h : mass v = 1) {η : ℝ} (hη : 0 < η)
    (hw : mass (v - w) ≤ η ^ 2 / 4) : value v ≤ value w + η := by
  apply value_le
  intro d
  have hh := score_diff v w d (half_pos hη)
  have hv := (score_le_mass v d).trans_eq h
  have h' := (score_le_mass (v-w) d).trans hw
  have h'' : score v d ≤ score w d + η := by
    apply le_of_mul_le_mul_left _ hη
    nlinarith only [hh, h', mul_le_mul_of_nonneg_left hv (sq_nonneg η)]
  exact h''.trans (add_le_add_left (score_le_value w d) η)

def embedIso (e : A ↪ U) : Iso A U := by
  classical
  refine ⟨fun u a => if e a = u then 1 else 0, ?_⟩
  intro c
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro u hu
    simp [show ∀ a, e a ≠ u from fun a h => hu ⟨a,h⟩]
  · intro a
    simp [e.injective.eq_iff]

end
end Flat
end QuantumCDS
end


-- Quantum/FlatSplit.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

structure Split (U A T : Type) [Fintype T] where
  code : A ↪ U × T
  z : U → T → ℂ
  unit : ∀ u, ∑ t, ‖z u t‖ ^ 2 = 1
  support : ∀ u t, z u t ≠ 0 → (u,t) ∈ Set.range code

namespace Split

def prod (d : Split U A T) (b : Split V B H) : Split (U × V) (A × B) (T × H) where
  code := {
    toFun := fun p => (((d.code p.1).1, (b.code p.2).1), (d.code p.1).2, (b.code p.2).2)
    inj' := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (d.code.injective (Prod.ext h.1.1 h.2.1))
        (b.code.injective (Prod.ext h.1.2 h.2.2))
  }
  z := fun u t => d.z u.1 t.1 * b.z u.2 t.2
  unit u := by
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, b.unit, mul_one, d.unit]
  support u t h := by
    obtain ⟨a,ha⟩ := d.support _ _ (left_ne_zero_of_mul h)
    obtain ⟨c,hc⟩ := b.support _ _ (right_ne_zero_of_mul h)
    refine ⟨(a,c), ?_⟩
    change (((d.code a).1, (b.code c).1), (d.code a).2, (b.code c).2) = _
    rw [ha,hc]

variable [DecidableEq T] (d : Split U A T)

def copy (v : Wave X U) : Wave (X × T) A := fun s x a =>
  if (d.code a).2 = x.2 then d.z (d.code a).1 x.2 * v s x.1 (d.code a).1 else 0

def op : Iso U (A × T) := by
  classical
  refine ⟨fun p u => if (d.code p.1).2 = p.2 then
    (if (d.code p.1).1 = u then d.z u p.2 else 0) else 0, ?_⟩
  intro c
  rw [Fintype.sum_prod_type]
  have he (a : A) (t : T) : (∑ u, (if (d.code a).2 = t then
      (if (d.code a).1 = u then d.z u t else 0) else 0) * c u) =
      if (d.code a).2 = t then d.z (d.code a).1 t * c (d.code a).1 else 0 := by
    by_cases h : (d.code a).2 = t <;> simp [h]
  simp only [he, apply_ite (fun x : ℂ => ‖x‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_ite_eq, mem_univ, ite_true]
  calc
    _ = ∑ p : U × T, ‖d.z p.1 p.2 * c p.1‖ ^ 2 := by
      refine Fintype.sum_of_injective d.code d.code.injective _ _ ?_ (fun _ => rfl)
      intro p hp
      have hh : d.z p.1 p.2 = 0 := by
        by_contra hn
        exact hp (d.support _ _ hn)
      simp [hh]
    _ = _ := by
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← sum_mul, d.unit, one_mul]

omit [Fintype X] in
theorem copy_eq (v : Wave X U) : d.copy v = channel d.op v := by
  classical
  funext s x a
  by_cases h : (d.code a).2 = x.2 <;> simp [channel, op, copy, h]

theorem copy_mass (v : Wave X U) : mass (d.copy v) = mass v := d.copy_eq v ▸ channel_mass d.op v

theorem copy_upper (v : Wave X U) : value (d.copy v) ≤ value v := by
  rw [copy_eq]
  exact channel_value _ _

def smear (v : Wave X U) : Wave (X × T) U := fun s x u => d.z u x.2 * v s x.1 u

def duplicate (w : Wave (X × T) U) : Wave ((X × T) × T) U :=
  fun s x u => if x.1.2 = x.2 then w s x.1 u else 0

theorem duplicate_score (w : Wave (X × T) U) (b : Decoder U) :
    score (duplicate w) b = score w b := by
  simp only [score, Fintype.sum_prod_type, duplicate]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  rw [sum_eq_single t]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [Fintype X] in
theorem uncopy (v : Wave X U) :
    channel (embedIso d.code) (d.copy v) = duplicate (d.smear v) := by
  classical
  funext s x u
  by_cases he : (u,x.2) ∈ Set.range d.code
  · obtain ⟨a,ha⟩ := he
    simp only [channel, embedIso, ite_mul, one_mul, zero_mul, ← ha, d.code.injective.eq_iff,
      sum_ite_eq', mem_univ, ite_true]
    simp [copy, smear, duplicate, ha, eq_comm]
  · have hh : ∀ a, d.code a ≠ (u,x.2) := fun a h => he ⟨a,h⟩
    have hz : d.z u x.2 = 0 := not_ne_iff.mp fun h => he (d.support _ _ h)
    by_cases hx : x.1.2 = x.2 <;> simp [channel, embedIso, duplicate, smear, hh, hx, hz]

theorem copy_lower (v : Wave X U) : value (d.smear v) ≤ value (d.copy v) := by
  apply value_le
  intro b
  rw [← duplicate_score (d.smear v) b, ← d.uncopy]
  exact (score_le_value _ _).trans (channel_value _ _)

end Split
end
end Flat
end QuantumCDS
end


-- Quantum/FlatAxes.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

open Matrix

open scoped ComplexOrder

def across (f : Frame I S U X) : Frame I S X U := fun i s x u => f i s u x

def weight (f : Frame I S U X) (u : U) := ∑ i, ∑ s, ∑ x, ‖f i s u x‖ ^ 2

def Rows (f : Frame I S U X) : Prop :=
  ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) =
    ∑ u, weight f u * ‖c u‖ ^ 2

omit [Fintype I] in
theorem across_thin {f : Frame I S U X} (hf : Thin f) : Thin (across f) := by
  intro i
  exact le_trans (le_of_eq (sum_congr rfl fun s _ => sum_comm)) (hf i)

theorem weight_bound {f : Frame I S U X} (hf : Thin f) :
    (∑ u, weight f u) ≤ Fintype.card I := by
  unfold weight
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_) (by simp)
  rw [sum_comm]
  exact hf i

omit [Fintype U] in
theorem weight_nonneg (f : Frame I S U X) (u : U) : 0 ≤ weight f u := by
  unfold weight
  positivity

theorem orthogonalize [DecidableEq U] (K : Matrix U J ℂ) :
    ∃ a : unitaryGroup U ℂ, ∀ c : U → ℂ,
      (∑ j, ‖∑ u, (a.val * K) u j * c u‖ ^ 2) =
        ∑ u, (∑ j, ‖(a.val * K) u j‖ ^ 2) * ‖c u‖ ^ 2 := by
  let h := (posSemidef_self_mul_conjTranspose K).isHermitian
  let a := star h.eigenvectorUnitary
  let P := a.val * K
  have he : P * Pᴴ = diagonal (fun u => (h.eigenvalues u : ℂ)) := by
    have hh := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hh
    rw [show P = a.val * K from rfl, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc a.val K Kᴴ]
    exact hh
  refine ⟨a, fun c => ?_⟩
  apply Complex.ofReal_injective
  calc
    _ = ∑ u, ∑ v, (P * Pᴴ) u v * (c u * star (c v)) := by
      change ((∑ j, ‖∑ u, P u j * c u‖ ^ 2 : ℝ) : ℂ) = _
      simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def,
        star_sum, star_mul, Matrix.mul_apply, conjTranspose_apply, sum_mul, mul_sum]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ u, (P * Pᴴ) u u * (c u * star (c u)) := by
      rw [he]
      simp [diagonal_apply]
    _ = _ := by
      change _ = ((∑ u, (∑ j, ‖P u j‖ ^ 2) * ‖c u‖ ^ 2 : ℝ) : ℂ)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.sq_norm,
        ← Complex.mul_conj, Complex.star_def, Matrix.mul_apply, conjTranspose_apply]

theorem row_rotation [DecidableEq U] (f : Frame I S U X) :
    ∃ a : unitaryGroup U ℂ, ∀ b : Iso X B, Rows (turn f (unitIso a) b) := by
  let K : Matrix U (I × S × X) ℂ := fun u p => f p.1 p.2.1 u p.2.2
  obtain ⟨a, ha⟩ := orthogonalize K
  refine ⟨a, fun b c => ?_⟩
  have h (i : I) (s : S) :
      (∑ j, ‖∑ u, turn f (unitIso a) b i s u j * c u‖ ^ 2) =
       ∑ x, ‖∑ u, (a.val * K) u (i,s,x) * c u‖ ^ 2 := by
    refine Eq.trans ?_ (b.preserves (fun x => ∑ u, (a.val * K) u (i,s,x) * c u))
    refine sum_congr rfl fun j _ => ?_
    congr 2
    have he (u : U) : turn f (unitIso a) b i s u j =
        ∑ x, b.amp j x * (a.val * K) u (i,s,x) :=
      pair_swap (unitIso a) b (f i s) u j
    simp only [he, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [h, weight]
  simp only [turn, pair_row]
  have hc := ha c
  simp only [Fintype.sum_prod_type] at hc
  exact hc

theorem axes [DecidableEq U] [DecidableEq X] (f : Frame I S U X) :
    ∃ (a : unitaryGroup U ℂ) (b : unitaryGroup X ℂ),
      Rows (turn f (unitIso a) (unitIso b)) ∧ Rows (across (turn f (unitIso a) (unitIso b))) := by
  obtain ⟨a,ha⟩ := row_rotation (B := X) f
  obtain ⟨b,hb⟩ := row_rotation (B := U) (across f)
  refine ⟨a,b,ha _,?_⟩
  have he : across (turn f (unitIso a) (unitIso b)) =
      turn (across f) (unitIso b) (unitIso a) := by
    funext i s x u
    exact pair_swap (unitIso a) (unitIso b) (f i s) u x
  rw [he]
  exact hb _

end
end Flat
end QuantumCDS
end


-- Quantum/FlatEdge.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

theorem bessel {f : Frame I S U X} (hf : Rows f) (i : I) (s : S) (x : X) :
    (∑ u, ‖f i s u x‖ ^ 2 / weight f u) ≤ 1 := by
  classical
  let k := fun (p : I × S × X) (u : U) => f p.1 p.2.1 u p.2.2 / (Real.sqrt (weight f u) : ℂ)
  have hc : Output.Contractive k := by
    intro c
    simp only [k, Fintype.sum_prod_type, div_mul_eq_mul_div, mul_div_assoc]
    rw [hf (fun u => c u / (Real.sqrt (weight f u) : ℂ))]
    refine sum_le_sum fun u _ => ?_
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (weight_nonneg f u), ← mul_div_assoc, mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (div_self_le_one _)
  have h := hc.adjoint (fun p => if p = (i,s,x) then 1 else 0)
  simpa [k, apply_ite (fun x : ℂ => ‖x‖ ^ 2), norm_div, div_pow,
    Real.sq_sqrt (weight_nonneg f _)] using h

theorem finite_cauchy (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ z) 2) ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => ‖z i‖)

theorem thin_energy {g : Frame I T V Y} (hg : Thin g) (c : I → ℂ) :
    energy g c ≤ (Fintype.card I : ℝ) * ∑ i, ‖c i‖ ^ 2 := by
  calc
    _ ≤ ∑ t, ∑ v, ∑ y, (Fintype.card I : ℝ) * ∑ i, ‖g i t v y * c i‖ ^ 2 :=
      sum_le_sum fun t _ => sum_le_sum fun v _ => sum_le_sum fun y _ => finite_cauchy _
    _ ≤ _ := by
      simp only [← mul_sum, norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      conv_lhs =>
        arg 2; ext t
        arg 2; ext v; rw [sum_comm]
      conv_lhs =>
        arg 2; ext t; rw [sum_comm]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      simp only [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (hg i)

omit [Fintype U] [Fintype X] in
theorem edge_dom (f : Frame I S U X) {g : Frame I T V Y} (hg : Thin g) (u : U) (x : X) :
    edge f g u x ≤ (Fintype.card I : ℝ) * ∑ i, ∑ s, ‖f i s u x‖ ^ 2 := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun _ _ => thin_energy hg _

omit [Fintype U] [Fintype X] in
theorem edge_nonneg (f : Frame I S U X) (g : Frame I T V Y) (u : U) (x : X) :
    0 ≤ edge f g u x := by
  simp only [edge, energy]
  positivity

omit [Fintype U] in
theorem edge_zero (f : Frame I S U X) {g : Frame I T V Y} (hg : Thin g)
    (u : U) (x : X) (h : weight f u = 0) : edge f g u x = 0 := by
  refine le_antisymm ((edge_dom f hg u x).trans ?_) (edge_nonneg _ _ _ _)
  suffices hh : (∑ i, ∑ s, ‖f i s u x‖ ^ 2) ≤ weight f u by
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) _)).trans (by rw [h, mul_zero])
  exact sum_le_sum fun i _ => sum_le_sum fun s _ =>
    single_le_sum (f := fun t => ‖f i s u t‖ ^ 2) (fun _ _ => by positivity) (mem_univ x)

theorem edge_row {f : Frame I S U X} (hf : Rows f) {g : Frame I T V Y} (hg : Thin g)
    (hs : Fintype.card S ≤ 2) (x : X) :
    ∑ u, edge f g u x / weight f u ≤ 2 * (Fintype.card I : ℝ)^2 := by
  calc
    _ ≤ ∑ u, ((Fintype.card I : ℝ) * ∑ i, ∑ s, ‖f i s u x‖ ^ 2) / weight f u :=
      sum_le_sum fun u _ => div_le_div_of_nonneg_right (edge_dom f hg u x) (weight_nonneg f u)
    _ = (Fintype.card I : ℝ) * ∑ i, ∑ s, ∑ u, ‖f i s u x‖ ^ 2 / weight f u := by
      simp only [mul_div_assoc, sum_div, ← mul_sum]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ (Fintype.card I : ℝ) * ∑ _i : I, ∑ _s : S, (1:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun s _ => bessel hf i s x)
        (by positivity)
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [← mul_assoc, mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

end
end Flat
end QuantumCDS
end


-- Quantum/FlatCopies.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

variable {D : ℕ}

def labels (D m : ℕ) (t : Fin D) : ℂ :=
  if t.val < m then (Real.sqrt m : ℂ)⁻¹ else 0

theorem label_count {m : ℕ} (hm : m ≤ D) :
    (∑ t : Fin D, if t.val < m then 1 else 0) = m := by
  calc
    _ = ∑ _ : Fin m, 1 := by
      symm
      refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ ?_ ?_
      · intro t ht
        simp [show ¬t.val < m from fun h => ht ⟨⟨t.val,h⟩,rfl⟩]
      · intro t
        simp [t.isLt]
    _ = _ := by simp

theorem labels_sq {m : ℕ} (t : Fin D) :
    ‖labels D m t‖ ^ 2 = if t.val < m then (m:ℝ)⁻¹ else 0 := by
  by_cases h : t.val < m <;>
    simp [labels, h, Real.sq_sqrt]

theorem labels_unit {m : ℕ} (h : 1 ≤ m) (hm : m ≤ D) :
    ∑ t : Fin D, ‖labels D m t‖ ^ 2 = 1 := by
  have he (t : Fin D) : ‖labels D m t‖ ^ 2 =
      ((if t.val < m then 1 else 0 : ℕ) : ℝ) * (m:ℝ)⁻¹ := by
    by_cases ht : t.val < m <;> simp [labels_sq, ht]
  have hp : (0 : ℝ) < m := by exact_mod_cast h
  simp only [he, ← sum_mul, ← Nat.cast_sum, label_count hm, mul_inv_cancel₀ hp.ne']

theorem make_split [Nonempty U] (m : U → ℕ) (hm : ∀ u, 1 ≤ m u) (hs : ∑ u, m u ≤ D) :
    ∃ d : Split U (Fin D) (Fin D), d.z = fun u => labels D (m u) := by
  classical
  have hd (u : U) : m u ≤ D := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
    (mem_univ u)).trans hs
  let s := univ.filter (fun p : U × Fin D => p.2.val < m p.1)
  have hc : s.card ≤ D := by
    simp only [s, card_filter, Fintype.sum_prod_type, label_count (hd _)]
    exact hs
  have hu : D ≤ (univ : Finset (U × Fin D)).card := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨r, hr, _, hcr⟩ := exists_subsuperset_card_eq (subset_univ s) hc hu
  let e := (Fintype.equivFinOfCardEq (α := ↥r) (by simpa using hcr)).symm
  let c : Fin D ↪ U × Fin D := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨c, fun u => labels D (m u), fun u => labels_unit (hm u) (hd u), ?_⟩, rfl⟩
  intro u t h
  have ht : t.val < m u := by
    by_contra hn
    simp [labels, hn] at h
  have hp : (u,t) ∈ r := hr (mem_filter.mpr ⟨mem_univ _, ht⟩)
  let p : ↥r := ⟨(u,t),hp⟩
  refine ⟨e.symm p, ?_⟩
  change (e (e.symm p)).val = _
  rw [e.apply_symm_apply]

namespace Split

variable [DecidableEq T] (d : Split U A T)

def spread (f : Frame I S U X) : Frame I S A (X × T) :=
  fun i s a x => if (d.code a).2 = x.2 then d.z (d.code a).1 x.2 * f i s (d.code a).1 x.1 else 0

theorem spread_bound {f : Frame I S U X} (hf : Rows f) {b : ℝ}
    (hb : ∀ u t, weight f u * ‖d.z u t‖ ^ 2 ≤ b) (c : A → ℂ) :
    (∑ i, ∑ s, ∑ x, ‖∑ a, d.spread f i s a x * c a‖ ^ 2) ≤ b * ∑ a, ‖c a‖ ^ 2 := by
  classical
  let v (p : U × T) := ∑ a, if d.code a = p then c a else 0
  have hv (a : A) : v (d.code a) = c a := by
    simp [v, d.code.injective.eq_iff]
  have hv' (p : U × T) (hp : p ∉ Set.range d.code) : v p = 0 := by
    simp [v, show ∀ a, d.code a ≠ p from fun a h => hp ⟨a,h⟩]
  have he (i : I) (s : S) (x : X) (t : T) :
      (∑ a, d.spread f i s a (x,t) * c a) = ∑ u, f i s u x * (d.z u t * v (u,t)) := by
    calc
      _ = ∑ p : U × T, if p.2 = t then f i s p.1 x * (d.z p.1 t * v p) else 0 := by
        refine Fintype.sum_of_injective d.code d.code.injective _ _ ?_ ?_
        · intro p hp
          simp [hv' p hp]
        · intro a
          rw [hv]
          by_cases h : (d.code a).2 = t <;> simp [spread, h, mul_comm, mul_left_comm]
      _ = _ := by simp [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, he]
  conv_lhs =>
    arg 2; ext i; arg 2; ext s; rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  calc
    _ ≤ ∑ t, ∑ u, b * ‖v (u,t)‖ ^ 2 := by
      refine sum_le_sum fun t _ => ?_
      rw [hf (fun u => d.z u t * v (u,t))]
      refine sum_le_sum fun u _ => ?_
      rw [norm_mul, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb u t) (sq_nonneg _)
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum]
      congr 1
      rw [← Fintype.sum_prod_type' (fun u t => ‖v (u,t)‖ ^ 2)]
      symm
      refine Fintype.sum_of_injective d.code d.code.injective _ _ ?_ ?_
      · intro p hp
        simp [hv' p hp]
      · intro a
        rw [hv]

end Split
end
end Flat
end QuantumCDS
end


-- Quantum/FlatError.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

def disagree (z w : T → ℂ) : ℝ := by
  classical
  exact if z = w then 0 else 1

theorem agree (z : T → ℂ) : disagree z z = 0 := by simp [disagree]

theorem disagree_range (z w : T → ℂ) : disagree z w ∈ Set.Icc (0:ℝ) 1 := by
  unfold disagree
  split <;> simp

theorem label_error {z w : T → ℂ} (hz : ∑ t, ‖z t‖ ^ 2 = 1) (hw : ∑ t, ‖w t‖ ^ 2 = 1) :
    (∑ t, ‖z t - w t‖ ^ 2) ≤ 4 * disagree z w := by
  unfold disagree
  split
  · next h => simp [h]
  · calc
      _ ≤ ∑ t, 2 * ‖z t‖^2 + ∑ t, 2 * ‖w t‖^2 := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun t _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
        nlinarith [sq_nonneg (‖z t‖ - ‖w t‖)]
      _ = _ := by rw [← mul_sum, ← mul_sum,hz,hw]; norm_num

def shadow (z : X → T → ℂ) (v : Wave X U) : Wave (X × T) U :=
  fun s x u => z x.1 x.2 * v s x.1 u

theorem shadow_mass {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) (v : Wave X U) :
    mass (shadow z v) = mass v := by
  simp only [mass, shadow, Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, ← sum_mul,
    hz, one_mul]

theorem shadow_value {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) (v : Wave X U) :
    value (shadow z v) = value v := by
  suffices h : score (shadow z v) = score v from by rw [value, value, h]
  funext b
  have he (x : X) (t : T) (j : b.Env) :
      (∑ s, ∑ u, b.op.amp (s,j) u * shadow z v s (x,t) u) =
      z x t * ∑ s, ∑ u, b.op.amp (s,j) u * v s x u := by
    simp only [shadow, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [score, Fintype.sum_prod_type, he, norm_mul, mul_pow, ← mul_sum, ← sum_mul,
    hz, one_mul]

namespace Split

variable (d : Split U A T)

def error (z : X → T → ℂ) (v : Wave X U) :=
  ∑ s, ∑ x, ∑ u, disagree (d.z u) (z x) * ‖v s x u‖ ^ 2

omit [Fintype A] in
theorem shadow_error {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) (v : Wave X U) :
    mass (shadow z v - d.smear v) ≤ 4 * d.error z v := by
  simp only [mass, shadow, smear, Pi.sub_apply, Fintype.sum_prod_type, error, mul_sum]
  refine sum_le_sum fun s _ => sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  simp only [← sub_mul, norm_mul, mul_pow, ← sum_mul, ← mul_assoc, norm_sub_rev (z x _)]
  exact mul_le_mul_of_nonneg_right (label_error (d.unit u) (hz x)) (by positivity)

theorem copy_close [DecidableEq T] {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1)
    {v : Wave X U} (hv : mass v = 1) {η : ℝ} (hη : 0 < η) (he : d.error z v ≤ η ^ 2 / 16) :
    |value (d.copy v) - value v| ≤ η := by
  have h := transfer (v := shadow z v) (w := d.smear v) ((shadow_mass hz v).trans hv) hη
    ((d.shadow_error hz v).trans (by linarith))
  rw [shadow_value hz] at h
  exact abs_sub_le_iff.mpr ⟨by linarith [d.copy_upper v], by linarith [d.copy_lower v]⟩

def risk (z : X → T → ℂ) (f : Frame I S U X) (g : Frame I J V Y) :=
  ∑ u, ∑ x, disagree (d.z u) (z x) * edge f g u x

omit [Fintype A] in
theorem risk_eq (z : X → T → ℂ) (f : Frame I S U X) {g : Word n → Frame I J V Y}
    (hg : Consistent g) (p q : Word n) : d.risk z f (g p) = d.risk z f (g q) := by
  rw [risk, risk, edge_eq f hg p q]

omit [Fintype A] in
theorem risk_left (z : X → T → ℂ) (f : Frame I Q U X) (g : Frame I Unit V Y) :
    (∑ s, ∑ p, ∑ q, disagree (d.z q.1) (z p.1) * ‖join f g s p q‖ ^ 2) =
      d.risk z f g := by
  simp only [risk, edge, energy, join, Fintype.sum_prod_type, Fintype.sum_unique,
    mul_comm (g _ _ _ _), mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

omit [Fintype A] in
theorem risk_right (z : X → T → ℂ) (f : Frame I Unit U X) (g : Frame I Q V Y) :
    (∑ s, ∑ p, ∑ q, disagree (d.z q.2) (z p.2) * ‖join g f s p q‖ ^ 2) =
      d.risk z f g := by
  simp only [risk, edge, energy, join, Fintype.sum_prod_type, Fintype.sum_unique, mul_sum]
  conv_lhs =>
    arg 2; ext s; arg 2; ext y; arg 2; ext x; rw [sum_comm]
  conv_lhs =>
    arg 2; ext s; arg 2; ext y; rw [sum_comm]
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

omit [Fintype A] [Fintype B] in
theorem pair_error (b : Split V B H) (z : X → T → ℂ) (w : Y → H → ℂ)
    (f : Frame I Q U X) (g : Frame I Unit V Y) :
    (d.prod b).error (fun p t => z p.1 t.1 * w p.2 t.2) (join f g) ≤
      d.risk z f g + b.risk w g f := by
  rw [← risk_left, ← risk_right]
  simp only [error, ← sum_add_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : (d.prod b).z q = fun t => d.z q.1 t.1 * b.z q.2 t.2 := rfl
  rw [he]
  by_cases h : d.z q.1 = z p.1
  · by_cases h' : b.z q.2 = w p.2
    · simp [h,h',agree]
    · refine (disagree_range _ _).2.trans ?_
      simp [disagree,h',h]
  · refine (disagree_range _ _).2.trans ?_
    have ht : disagree (d.z q.1) (z p.1) = 1 := by simp [disagree,h]
    rw [ht]
    exact le_add_of_nonneg_right (disagree_range _ _).1

end Split
end
end Flat
end QuantumCDS
end


-- Quantum/FlatSpread.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

namespace Split

variable [DecidableEq T] [DecidableEq H] (d : Split U A T) (b : Split V B H)

omit [Fintype U] [Fintype X] [Fintype V] [Fintype Y] [Fintype A] [Fintype B] in
theorem spread_join (f : Frame I Q U X) (g : Frame I Unit V Y) (s : Q)
    (p : (X × T) × (Y × H)) (q : A × B) :
    join (d.spread f) (b.spread g) s p q =
      (d.prod b).copy (join f g) s ((p.1.1,p.2.1),p.1.2,p.2.2) q := by
  have hc : (d.prod b).code q = (((d.code q.1).1, (b.code q.2).1), (d.code q.1).2, (b.code q.2).2) := rfl
  have hz : (d.prod b).z = fun u t => d.z u.1 t.1 * b.z u.2 t.2 := rfl
  simp only [join, spread, copy, hc, hz, Prod.mk.injEq]
  by_cases h : (d.code q.1).2 = p.1.2
  · by_cases h' : (b.code q.2).2 = p.2.2
    · simp only [h,h', and_self, ite_true, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [h']
  · simp [h]

theorem spread_mass (f : Frame I Q U X) (g : Frame I Unit V Y) :
    mass (join (d.spread f) (b.spread g)) = mass (join f g) := by
  rw [← (d.prod b).copy_mass (join f g)]
  refine sum_congr rfl fun s _ => ?_
  refine Fintype.sum_equiv (Equiv.prodProdProdComm X T Y H) _ _ fun p => ?_
  exact sum_congr rfl fun q _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (d.spread_join b f g s p q)

omit [Fintype U] [Fintype V] in
theorem spread_value (f : Frame I Q U X) (g : Frame I Unit V Y) :
    value (join (d.spread f) (b.spread g)) = value ((d.prod b).copy (join f g)) := by
  suffices hh : score (join (d.spread f) (b.spread g)) = score ((d.prod b).copy (join f g)) from
    by rw [value, value, hh]
  funext r
  simp only [score]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodProdProdComm X T Y H) _ _ fun p => ?_
  simp only [spread_join]
  rfl

theorem spread_close {f : Frame I Q U X} {g : Frame I Unit V Y}
    {z : X → T → ℂ} {w : Y → H → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1)
    (hw : ∀ y, ∑ t, ‖w y t‖ ^ 2 = 1) (hm : mass (join f g) = 1) {η : ℝ} (hη : 0 < η)
    (hf : d.risk z f g ≤ η ^ 2 / 32) (hg : b.risk w g f ≤ η ^ 2 / 32) :
    |value (join (d.spread f) (b.spread g)) - value (join f g)| ≤ η := by
  rw [spread_value]
  refine (d.prod b).copy_close (z := fun p t => z p.1 t.1 * w p.2 t.2) ?_ hm hη ?_
  · intro p
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, hw, mul_one, hz]
  · exact (d.pair_error b z w f g).trans (by linarith)

end Split
end
end Flat
end QuantumCDS
end


-- Quantum/FlatShift.lean

section

namespace QuantumCDS.Flat

noncomputable section

variable {N : ℕ}

private def index (s : Fin N) (x : ℝ) : ℤ := ⌊(x + s.val) / N⌋

private def lower (s : Fin N) (x : ℝ) : ℤ := index s x * N - s.val

private theorem covers (s : Fin N) (x : ℝ) :
    (lower s x : ℝ) ≤ x ∧ x < lower s x + N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt s.isLt
  have h1 := (le_div_iff₀ hn).mp (Int.floor_le ((x + s.val) / N))
  have h2 := (div_lt_iff₀ hn).mp (Int.lt_floor_add_one ((x + s.val) / N))
  simp only [lower, index, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  constructor <;> linarith

private theorem right_boundary (s : Fin N) {x y : ℝ} (h : x ≤ y)
    (h' : index s x ≠ index s y) : x < lower s y := by
  have he : index s x ≤ index s y := by
    unfold index
    apply Int.floor_mono
    gcongr
  have hs : (index s x : ℝ) + 1 ≤ (index s y : ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt (lt_of_le_of_ne he h')
  have hc := (covers s x).2
  simp only [lower, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hc ⊢
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ))]

private theorem at_most_one_ordered {s t : Fin N} {x y : ℝ} (h : x ≤ y) (h' : y ≤ x+1)
    (hs : index s x ≠ index s y) (ht : index t x ≠ index t y) : s = t := by
  have hi {i j : ℤ} (h1 : x < i) (h2 : (j:ℝ) ≤ y) : j ≤ i := by
    apply Int.lt_add_one_iff.mp
    exact_mod_cast (by linarith : (j:ℝ) < i+1)
  have he : lower s y = lower t y :=
    le_antisymm (hi (right_boundary t h ht) (covers s y).1)
      (hi (right_boundary s h hs) (covers t y).1)
  have hm : (s.val : ℤ) ≡ t.val [ZMOD N] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨index t y - index s y, ?_⟩
    unfold lower at he
    linarith
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast t.isLt)] at hm
  exact Fin.ext (by exact_mod_cast hm)

private theorem at_most_one {s t : Fin N} {x y : ℝ} (h : x ≤ y+1) (h' : y ≤ x+1)
    (hs : index s x ≠ index s y) (ht : index t x ≠ index t y) : s = t := by
  rcases le_total x y with hxy | hyx
  · exact at_most_one_ordered hxy h' hs ht
  · exact at_most_one_ordered hyx h (Ne.symm hs) (Ne.symm ht)

private def coord (T x : ℝ) : ℝ := Real.logb 2 x / Real.logb 2 T

private def endpoint (T : ℝ) (s : Fin N) (x : ℝ) : ℝ :=
  (lower s (coord T x) : ℝ) * Real.logb 2 T

def copies (n : ℕ) (T : ℝ) (s : Fin N) (x : ℝ) : ℕ :=
  if 0 < x then ⌊n * (2:ℝ)^endpoint T s x⌋₊ + 1 else 1

theorem copies_pos (n : ℕ) (T : ℝ) (s : Fin N) (x : ℝ) : 1 ≤ copies n T s x := by
  unfold copies
  split <;> omega

variable {n : ℕ} {T x y : ℝ}

private theorem lower_bound (hT : 1 < T) (s : Fin N) (x : ℝ) :
    endpoint T s x ≤ Real.logb 2 x ∧
    Real.logb 2 x ≤ N * Real.logb 2 T + endpoint T s x := by
  have hT' := Real.logb_pos (by norm_num : (1:ℝ) < 2) hT
  obtain ⟨h1,h2⟩ := covers s (coord T x)
  exact ⟨(le_div_iff₀ hT').mp h1, by
    unfold endpoint
    rw [add_comm, ← add_mul]
    exact (div_le_iff₀ hT').mp h2.le⟩

theorem copies_le (n : ℕ) (hT : 1 < T) (s : Fin N) (hx : 0 ≤ x) :
    (copies n T s x : ℝ) ≤ n * x + 1 := by
  unfold copies
  split
  next hx' =>
    push_cast
    gcongr
    have hu : (2:ℝ)^endpoint T s x ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (lower_bound hT s x).1).trans_eq (Real.rpow_logb (by norm_num) (by norm_num) hx')
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  next => simp [mul_nonneg (Nat.cast_nonneg n) hx]

theorem le_copies (n : ℕ) (hT : 1 < T) (s : Fin N) (hx : 0 ≤ x) :
    x * n ≤ (2:ℝ)^(N * Real.logb 2 T) * (copies n T s x : ℝ) := by
  rcases eq_or_lt_of_le hx with h|h
  · subst x
    rw [zero_mul]
    positivity
  have hu := (Real.logb_le_iff_le_rpow (by norm_num) h).mp (lower_bound hT s x).2
  rw [Real.rpow_add (by norm_num)] at hu
  rw [copies, if_pos h]
  push_cast
  calc
    _ ≤ ((2:ℝ)^(N * Real.logb 2 T) * 2^endpoint T s x) * n :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (2:ℝ)^(N * Real.logb 2 T) * (n * 2^endpoint T s x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)

private theorem coord_le (hT : 1 < T) (hx : 0 < x) (hy : 0 < y) (h : x ≤ T*y) :
    coord T x ≤ coord T y + 1 := by
  have hT' : 0 < T := by linarith
  have hm := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx h
  rw [Real.logb_mul hT'.ne' hy.ne'] at hm
  unfold coord
  rw [← div_self (Real.logb_pos (by norm_num : (1:ℝ) < 2) hT).ne', ← add_div, add_comm]
  exact div_le_div_of_nonneg_right hm (Real.logb_pos (by norm_num) hT).le

theorem separated_unique (n : ℕ) (hT : 1 < T) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ T*y) (hyx : y ≤ T*x) {s t : Fin N}
    (hs : copies n T s x ≠ copies n T s y) (ht : copies n T t x ≠ copies n T t y) :
    s = t := by
  apply at_most_one (coord_le hT hx hy hxy) (coord_le hT hy hx hyx)
  · intro h
    apply hs
    simp only [copies, if_pos hx, if_pos hy, endpoint, lower, h]
  · intro h
    apply ht
    simp only [copies, if_pos hx, if_pos hy, endpoint, lower, h]

end
end Flat
end QuantumCDS
end


-- Quantum/FlatMass.lean

section

namespace QuantumCDS.Flat

open Finset

variable {N : ℕ} {T x y w : ℝ}

private theorem near_mass (n N : ℕ) (hT : 1 < T) (hx : 0 < x) (hy : 0 < y)
    (hw : 0 ≤ w) (hxy : x ≤ T*y) (hyx : y ≤ T*x) :
    (∑ s : Fin N, if copies n T s x = copies n T s y then 0 else w) ≤ w := by
  by_cases h : ∃ t : Fin N, copies n T t x ≠ copies n T t y
  · obtain ⟨t, ht⟩ := h
    rw [sum_eq_single t]
    · simp [ht]
    · intro s _ hst
      exact if_pos (by
        by_contra hs
        exact hst (separated_unique n hT hx hy hxy hyx hs ht))
    · simp
  · push Not at h
    simpa [h] using hw

private theorem edge_mass (n N : ℕ) (hT : 1 < T) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hx0 : x = 0 → w = 0) (hy0 : y = 0 → w = 0) :
    (∑ s : Fin N, if copies n T s x = copies n T s y then 0 else w) ≤
      w + N/T * (x*(w/y) + y*(w/x)) := by
  have ht : 0 < T := by linarith
  rcases eq_or_lt_of_le hx with h|hx'
  · simp [hx0 h.symm]
  rcases eq_or_lt_of_le hy with h|hy'
  · simp [hy0 h.symm]
  by_cases h : x ≤ T*y ∧ y ≤ T*x
  · exact (near_mass n N hT hx' hy' hw h.1 h.2).trans (le_add_of_nonneg_right (by positivity))
  have hfar : T * w ≤ x*(w/y) + y*(w/x) := by
    rcases not_and_or.mp h with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc
        T*w = T*y*(w/y) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      calc
        T*w = T*x*(w/x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
  calc
    _ ≤ ∑ _s : Fin N, w := sum_le_sum fun s _ => by split <;> simp [hw]
    _ = N/T * (T*w) := by simp; field_simp
    _ ≤ _ := le_add_of_nonneg_of_le hw (mul_le_mul_of_nonneg_left hfar (by positivity))

variable {A E : Type} [Fintype A] [Fintype E] {d : ℕ}

private theorem inverse_sum (l : A → ℝ) (r : E → ℝ) (W : A → E → ℝ)
    (hl : ∀ a, 0 ≤ l a) (hl' : (∑ a, l a) ≤ d)
    (hinv : ∀ a, (∑ e, W a e / r e) ≤ 2*(d:ℝ)^2) :
    (∑ a, ∑ e, l a * (W a e / r e)) ≤ 2*(d:ℝ)^3 := by
  calc
    _ = ∑ a, l a * (∑ e, W a e / r e) := by simp only [mul_sum]
    _ ≤ ∑ a, l a * (2*(d:ℝ)^2) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinv a) (hl a)
    _ = (∑ a, l a) * (2*(d:ℝ)^2) := (sum_mul _ _ _).symm
    _ ≤ d * (2*(d:ℝ)^2) := mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = _ := by ring

theorem good_shift (n : ℕ) {ε : ℝ} (hN : 0 < N) (hT : 1 < T)
    (hsize : 1 + N/T * (4*(d:ℝ)^3) ≤ N*ε) (l : A → ℝ) (r : E → ℝ) (W : A → E → ℝ)
    (hl : ∀ a, 0 ≤ l a) (hr : ∀ e, 0 ≤ r e) (hw : ∀ a e, 0 ≤ W a e)
    (hl' : (∑ a, l a) ≤ d) (hr' : (∑ e, r e) ≤ d) (hw' : (∑ a, ∑ e, W a e) ≤ 1)
    (hl0 : ∀ a e, l a = 0 → W a e = 0) (hr0 : ∀ a e, r e = 0 → W a e = 0)
    (hi : ∀ e, (∑ a, W a e / l a) ≤ 2*(d:ℝ)^2)
    (hj : ∀ a, (∑ e, W a e / r e) ≤ 2*(d:ℝ)^2) :
    ∃ s : Fin N, (∑ a, ∑ e, if copies n T s (l a) = copies n T s (r e) then 0 else W a e) ≤ ε := by
  have ht : 0 < T := by linarith
  let f (s : Fin N) (a : A) (e : E) :=
    if copies n T s (l a) = copies n T s (r e) then 0 else W a e
  have hfar : (∑ a, ∑ e, (l a*(W a e/r e) + r e*(W a e/l a))) ≤ 4*(d:ℝ)^3 := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun a e => r e*(W a e/l a))]
    linarith [inverse_sum l r W hl hl' hj, inverse_sum r l (fun e a => W a e) hr hr' hi]
  have hsum : (∑ s, ∑ a, ∑ e, f s a e) ≤ ∑ _s : Fin N, ε := by
    calc
      _ = ∑ a, ∑ e, ∑ s, f s a e := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a, ∑ e, (W a e + N/T * (l a*(W a e/r e) + r e*(W a e/l a))) :=
        sum_le_sum fun a _ => sum_le_sum fun e _ =>
          edge_mass n N hT (hl a) (hr e) (hw a e) (hl0 a e) (hr0 a e)
      _ ≤ 1 + N/T * (4*(d:ℝ)^3) := by
        simp only [sum_add_distrib, ← mul_sum]
        exact add_le_add hw' (mul_le_mul_of_nonneg_left (by simpa only [sum_add_distrib,
          ← mul_sum] using hfar) (by positivity))
      _ ≤ _ := by simpa using hsize
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨s,hs⟩

end Flat
end QuantumCDS
end


-- Quantum/FlatCoarsen.lean

section

namespace QuantumCDS.Flat

open Finset

private theorem scale_bound {d N : ℕ} {u : ℝ} (hd : 1 ≤ (d:ℝ)) (hu : 1 ≤ u) :
    (2:ℝ)^(N * Real.logb 2 (u*(d:ℝ)^3)) * (d+1) ≤
      (2:ℝ)^((1+N*(3+Real.logb 2 u))*(1+Real.logb 2 d)) := by
  have hd' : 0 < (d:ℝ) := by linarith
  have hu' : 0 < u := by linarith
  have hb : (1:ℝ) < 2 := by norm_num
  have hlog : N * Real.logb 2 (u*(d:ℝ)^3) + (1 + Real.logb 2 d) ≤
      (1+N*(3+Real.logb 2 u))*(1+Real.logb 2 d) := by
    rw [Real.logb_mul hu'.ne' (by positivity), Real.logb_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (mul_nonneg (Real.logb_nonneg hb hu) (Real.logb_nonneg hb hd)), Nat.cast_nonneg (α := ℝ) N]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hb.le hlog)
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) hd']
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem coarsen {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ (A E : Type) [Fintype A] [Fintype E], ∃ D : ℕ, 1 ≤ D ∧
        ∀ (l : A → ℝ) (r : E → ℝ) (W : A → E → ℝ),
          (∀ a, 0 ≤ l a) → (∀ e, 0 ≤ r e) → (∀ a e, 0 ≤ W a e) →
          (∑ a, l a) ≤ d → (∑ e, r e) ≤ d → (∑ a, ∑ e, W a e) ≤ 1 →
          (∀ a e, l a = 0 → W a e = 0) → (∀ a e, r e = 0 → W a e = 0) →
          (∀ e, (∑ a, W a e / l a) ≤ 2*(d:ℝ)^2) →
          (∀ a, (∑ e, W a e / r e) ≤ 2*(d:ℝ)^2) →
          ∃ (m : A → ℕ) (k : E → ℕ), (∀ a, 1 ≤ m a) ∧ (∀ e, 1 ≤ k e) ∧
            (∑ a, m a) ≤ D ∧ (∀ a, l a * D ≤ (2:ℝ)^(C*(1+Real.logb 2 d))*m a) ∧
            (∑ a, ∑ e, if m a = k e then 0 else W a e) ≤ ε := by
  let N := ⌈2/ε⌉₊
  let u := 8/ε
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNu : 2 ≤ (N:ℝ)*ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hu : 1 < u := (lt_div_iff₀ hε).mpr (by linarith)
  refine ⟨1 + N*(3+Real.logb 2 u), ?_, ?_⟩
  · have := Real.logb_pos (by norm_num : (1:ℝ) < 2) hu
    exact le_add_of_nonneg_right (by positivity)
  intro d hd A E _ _
  let n := Fintype.card A + 1
  refine ⟨n*(d+1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_⟩
  intro l r W hl hr hw hl' hr' hw' hl0 hr0 hi hj
  let T := u*(d:ℝ)^3
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hT : 1 < T := hu.trans_le (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hd'))
  have hsize : 1 + N/T * (4*(d:ℝ)^3) ≤ N*ε := by
    have hh : N/T * (4*(d:ℝ)^3) = N*ε/2 := by unfold T u; field_simp; ring
    linarith
  obtain ⟨s,hs⟩ := good_shift n hN hT hsize l r W hl hr hw hl' hr' hw' hl0 hr0 hi hj
  refine ⟨fun a => copies n T s (l a), fun e => copies n T s (r e),
    fun _ => copies_pos _ _ _ _, fun _ => copies_pos _ _ _ _, ?_, ?_, hs⟩
  · have hc : (Fintype.card A : ℝ) ≤ n := by unfold n; simp
    have hsum : (∑ a, (copies n T s (l a) : ℝ)) ≤ n*((d:ℝ)+1) := by
      calc
        _ ≤ ∑ a, ((n:ℝ)*l a + 1) := sum_le_sum fun a _ => copies_le n hT s (hl a)
        _ = n*(∑ a, l a) + (Fintype.card A : ℝ) := by
          simp [sum_add_distrib, ← mul_sum]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hsum
  · intro a
    push_cast
    calc
      _ = l a * n * ((d:ℝ)+1) := by ring
      _ ≤ ((2:ℝ)^(N*Real.logb 2 T) * (copies n T s (l a) : ℝ)) * (d+1) :=
        mul_le_mul_of_nonneg_right (le_copies n hT s (hl a)) (by positivity)
      _ = (2:ℝ)^(N*Real.logb 2 T) * (d+1) * (copies n T s (l a) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (scale_bound hd' hu.le) (by positivity)

end Flat
end QuantumCDS
end


-- Quantum/FlatChoose.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

def Bound (f : Frame I S U X) (b : ℝ) :=
  ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤ b * ∑ u, ‖c u‖ ^ 2

def Choices (ε C : ℝ) : Prop :=
  ∀ (n : ℕ) (I S U X T V Y : Type) [Fintype I] [Fintype S] [Fintype U]
    [Fintype X] [Fintype T] [Fintype V] [Fintype Y],
    1 ≤ Fintype.card I → Fintype.card S ≤ 2 →
    ∀ (f : Word n → Frame I S U X) (g : Word n → Frame I T V Y),
      (∀ p, Thin (f p)) → (∀ q, Thin (g q)) → Consistent g →
      (∀ p, Rows (f p) ∧ Rows (across (f p))) →
      (∀ p q, ∑ u, ∑ x, edge (f p) (g q) u x = 1) →
      ∃ (D : ℕ), 1 ≤ D ∧ ∃ (d : Word n → Split U (Fin D) (Fin D))
        (z : Word n → X → Fin D → ℂ), (∀ p x, ∑ t, ‖z p x t‖ ^ 2 = 1) ∧
        (∀ p, Bound ((d p).spread (f p)) ((2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / D)) ∧
        ∀ p q, (d p).risk (z p) (f p) (g q) ≤ ε

theorem choices {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ Choices ε C := by
  obtain ⟨C,hC,hc⟩ := coarsen hε hε'
  refine ⟨C,hC,?_⟩
  intro n I S U X T V Y _ _ _ _ _ _ _ hi hs f g hf hg hgc hr he
  obtain ⟨D,hD,hh⟩ := hc (Fintype.card I) hi U X
  have hn : Nonempty U := by
    by_contra! h
    have := he default default
    simp at this
  let K := (2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I)))
  have chooseOne (p : Word n) :
      ∃ (d : Split U (Fin D) (Fin D)) (z : X → Fin D → ℂ),
        (∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) ∧ Bound (d.spread (f p)) (K / D) ∧
        ∀ q, d.risk z (f p) (g q) ≤ ε := by
    obtain ⟨m,k,hm,hk,hmd,hb,hl⟩ := hh (weight (f p)) (weight (across (f p)))
      (edge (f p) (g p)) (weight_nonneg _) (weight_nonneg _) (edge_nonneg _ _)
      (weight_bound (hf p)) (weight_bound (across_thin (hf p))) (he p p).le
      (edge_zero _ (hg p)) (fun u x => edge_zero (across (f p)) (hg p) x u)
      (edge_row (hr p).1 (hg p) hs) (edge_row (hr p).2 (hg p) hs)
    obtain ⟨d,hd⟩ := make_split m hm hmd
    refine ⟨d, fun x => labels D (min (k x) D),
      fun x => labels_unit (le_min (hk x) hD) (min_le_right _ _), ?_, ?_⟩
    · refine d.spread_bound (hr p).1 ?_
      intro u t
      rw [hd, labels_sq]
      have hD' : (0:ℝ) < D := by exact_mod_cast hD
      have hm' : (0:ℝ) < m u := by exact_mod_cast hm u
      split
      · rw [← div_eq_mul_inv, div_le_div_iff₀ hm' hD']
        exact hb u
      · rw [mul_zero]
        unfold K
        positivity
    · intro q
      rw [Split.risk_eq _ _ _ hgc q p, Split.risk, hd]
      refine le_trans (sum_le_sum fun u _ => sum_le_sum fun x _ => ?_) hl
      by_cases h : m u = k x
      · have hmle : m u ≤ D := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
          (mem_univ u)).trans hmd
        simp [← h, min_eq_left hmle, agree]
      · simp only [h, ↓reduceIte]
        exact mul_le_of_le_one_left (edge_nonneg _ _ _ _) (disagree_range _ _).2
  choose d z hz hb hl using chooseOne
  exact ⟨D,hD,d,z,hz,hb,hl⟩

end
end Flat
end QuantumCDS
end


-- Quantum/FlatNorm.lean

section

namespace QuantumCDS.Flat

open Finset Matrix Output

open scoped ComplexOrder

variable {I S U V X Y : Type} [Fintype I] [Fintype S] [Fintype U] [Fintype V]
  [Fintype X] [Fintype Y]

private theorem gram_form (c z : I → ℂ) :
    star c ⬝ᵥ gram z *ᵥ c = ((‖star c ⬝ᵥ z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Output.gram, vecMulVec_mulVec, dotProduct_smul]
  change (star c ⬝ᵥ z) * (star z ⬝ᵥ c) = _
  rw [
    star_dotProduct z c, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem self_form (c : I → ℂ) :
    star c ⬝ᵥ c = ((∑ p, ‖c p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem present_bounded_of_form [DecidableEq U] [DecidableEq V]
    {v : Wave X (U × V)} {k : ℝ}
    (h : ∀ c : D U V → ℂ, (Fintype.card (D U V) : ℝ) *
      (∑ x, ‖unpack v x ⬝ᵥ c‖ ^ 2) ≤ (2:ℝ)^k * ∑ p, ‖c p‖ ^ 2) :
    boundedSpectrum (present v) k := by
  have hp : (present v).PosSemidef :=
    posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(PosSemidef.one.smul (by positivity : 0 ≤ (↑((2:ℝ)^k) : ℂ))).isHermitian.sub
    (hp.smul (by positivity : 0 ≤ (Fintype.card (D U V) : ℂ))).isHermitian, ?_⟩
  intro c
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, smul_mulVec, dotProduct_smul,
    dotProduct_smul, one_mulVec, self_form, present, sum_mulVec, dotProduct_sum]
  have hc := h (star c)
  simp only [Pi.star_apply, norm_star, dotProduct_comm _ (star c)] at hc
  simp only [gram_form, ← Complex.ofReal_sum, smul_eq_mul]
  exact_mod_cast hc

private theorem sq_sum (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖z i‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] using h

private theorem slice {f : Frame I S U X} {a : ℝ}
    (hf : ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤
      a * ∑ u, ‖c u‖ ^ 2) (i : I) (s : S) (c : U → ℂ) :
    (∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤ a * ∑ u, ‖c u‖ ^ 2 := by
  refine le_trans ?_ (hf c)
  refine le_trans ?_ (single_le_sum (f := fun i =>
    ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) (fun _ _ => by positivity) (mem_univ i))
  exact single_le_sum (f := fun s => ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ s)

private def term (f : Frame I Q U X) (g : Frame I Unit V Y) (c : D U V → ℂ)
    (p : I × Q) (q : X × Y) : ℂ :=
  ∑ v, g p.1 () v q.2 * ∑ u, f p.1 p.2 u q.1 * c ((p.2,u),v)

omit [Fintype X] [Fintype Y] in
private theorem unpack_join (f : Frame I Q U X) (g : Frame I Unit V Y)
    (c : D U V → ℂ) (q : X × Y) :
    unpack (join f g) q ⬝ᵥ c = ∑ p, term f g c p q := by
  simp only [unpack, join, dotProduct, D, Fintype.sum_prod_type, sum_mul, term, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring

private theorem term_sum {f : Frame I Q U X} {g : Frame I Unit V Y} {a b : ℝ}
    (hb : 0 ≤ b)
    (hf : ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤
      a * ∑ u, ‖c u‖ ^ 2)
    (hg : ∀ c : V → ℂ, (∑ i, ∑ s, ∑ y, ‖∑ v, g i s v y * c v‖ ^ 2) ≤
      b * ∑ v, ‖c v‖ ^ 2)
    (c : D U V → ℂ) (p : I × Q) :
    (∑ q, ‖term f g c p q‖ ^ 2) ≤ b * (a * ∑ u, ∑ v, ‖c ((p.2,u),v)‖ ^ 2) := by
  rw [Fintype.sum_prod_type]
  let z (x : X) (v : V) := ∑ u, f p.1 p.2 u x * c ((p.2,u),v)
  calc
    _ ≤ ∑ x, b * ∑ v, ‖z x v‖ ^ 2 := sum_le_sum fun x _ => slice hg p.1 () (z x)
    _ = b * (∑ v, ∑ x, ‖z x v‖ ^ 2) := by rw [← mul_sum, sum_comm]
    _ ≤ b * (∑ v, a * ∑ u, ‖c ((p.2,u),v)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => slice hf p.1 p.2 (fun u =>
        c ((p.2,u),v))) hb
    _ = _ := by rw [← mul_sum, sum_comm]

theorem present_bounded [DecidableEq U] [DecidableEq V]
    {f : Frame I Q U X} {g : Frame I Unit V Y} {a b k : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤
      a * ∑ u, ‖c u‖ ^ 2)
    (hg : ∀ c : V → ℂ, (∑ i, ∑ s, ∑ y, ‖∑ v, g i s v y * c v‖ ^ 2) ≤
      b * ∑ v, ‖c v‖ ^ 2)
    (hk : 4 * (Fintype.card I : ℝ)^2 * Fintype.card U * Fintype.card V * a * b ≤ (2:ℝ)^k) :
    boundedSpectrum (present (join f g)) k := by
  apply present_bounded_of_form
  intro c
  have hsum : (∑ q, ‖unpack (join f g) q ⬝ᵥ c‖ ^ 2) ≤
      (Fintype.card (I × Q) : ℝ) * ∑ p : I × Q, b * (a * ∑ u, ∑ v, ‖c ((p.2,u),v)‖ ^ 2) := by
    simp_rw [unpack_join]
    refine le_trans (sum_le_sum fun q _ => sq_sum fun p => term f g c p q) ?_
    rw [← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => term_sum hb hf hg c p)
      (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (by positivity))
  simp only [D, Q, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

end Flat
end QuantumCDS
end


-- Quantum/FlatPrepare.lean

section

namespace QuantumCDS.Flat

open Compression

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

omit [Fintype U] [Fintype V] in
theorem frame_rank (f : Word n → Frame I Q U X) (g : Word n → Frame I Unit V Y) :
    HasRank (fun x y => present (join (f x) (g y))) (Fintype.card I ^ 2) := by
  refine Output.from_index
    (fun x i j (p q : I) => ∑ a, f x p i.1 i.2 a * star (f x q j.1 j.2 a))
    (fun y k l p q => ∑ b, g y p () k b * star (g y q () l b)) ?_
  intro x y i j k l
  simp only [present, Matrix.sum_apply, Output.gram, Matrix.vecMulVec_apply, Pi.star_apply,
    Output.unpack, join, star_sum, star_mul, Fintype.sum_prod_type, sum_mul, mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem scale_le (n : ℕ) {d C : ℝ} (_hd : 1 ≤ d) (hc : 1 ≤ C) :
    (2+2*C)*(1+Real.logb 2 d) ≤ (2+2*C)*budget n (Real.logb 2 d) := by
  have hn : 0 ≤ Real.logb 2 ((n:ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) (by linarith)

theorem spectrum_cost {d a b C : ℝ} (n : ℕ) (hd : 1 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (hc : 1 ≤ C) :
    4 * d^2 * a * b * ((2:ℝ)^(C*(1+Real.logb 2 d)) / a) *
      ((2:ℝ)^(C*(1+Real.logb 2 d)) / b) ≤ (2:ℝ)^((2+2*C)*budget n (Real.logb 2 d)) := by
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (scale_le n hd hc))
  rw [show (2+2*C)*(1+Real.logb 2 d) = 1+1 + Real.logb 2 d + Real.logb 2 d +
      C*(1+Real.logb 2 d) + C*(1+Real.logb 2 d) by ring]
  have hd' : 0 < d := by linarith
  simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hd']
  field_simp
  ring

theorem rank_cost {d C ξ : ℝ} (n : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ C)
    (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Real.logb 2 (1 + d^2) ≤ (2+2*C)*(budget n (Real.logb 2 d) + Real.logb 2 (1/ξ)) := by
  have hd' : 0 < d := by linarith
  have hx : 0 ≤ Real.logb 2 (1/ξ) := Real.logb_nonneg (by norm_num)
    ((le_div_iff₀ hξ).mpr (by linarith))
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hd
  calc
    _ ≤ Real.logb 2 (2*d^2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    _ = 1 + 2 * Real.logb 2 d := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      norm_num
    _ ≤ (2+2*C)*(1+Real.logb 2 d) := by nlinarith
    _ ≤ _ := (scale_le n hd hc).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by linarith))

theorem prepare [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    {C : ℝ} (hc : 1 ≤ C) (hi : 1 ≤ Fintype.card I) (f : Word n → Frame I Q U X)
    (g : Word n → Frame I Unit V Y)
    (hf : ∀ x, Bound (f x) ((2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card U))
    (hg : ∀ y, Bound (g y) ((2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card V))
    (hm : ∀ x y, mass (join (f x) (g y)) = 1) :
    Prepared (fun x y => present (join (f x) (g y))) (2+2*C)
      (budget n (Real.logb 2 (Fintype.card I))) := by
  have hd : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hi
  constructor
  · intro x y
    exact ⟨present_density _ (hm x y),
      present_bounded (a := (2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card U)
        (b := (2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card V)
        (by positivity) (by positivity) (hf x) (hg y)
        (spectrum_cost n hd (by positivity) (by positivity) hc)⟩
  · intro ξ hξ hξ'
    refine ⟨_,_,frame_rank f g,?_,?_⟩
    · rw [Nat.cast_pow]
      exact rank_cost n hd hc hξ hξ'
    · intro x y
      rw [sub_self, show nuclear (0 : Matrix ((Q × U) × V) ((Q × U) × V) ℂ) = 0 by
        simpa using nuclear_smul 0 (0 : Matrix ((Q × U) × V) ((Q × U) × V) ℂ)]
      exact hξ.le

end
end Flat
end QuantumCDS
end


-- Quantum/Prior.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

open Flat Compression Matrix

private theorem index_positive {I : Type} [Fintype I] (f : Frame I Q U X) (g : Frame I Unit V Y)
    (hm : mass (Flat.join f g) = 1) : 1 ≤ Fintype.card I := by
  by_contra! h
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
  simp [mass, Flat.join] at hm

theorem prior_preparation : PriorPreparation := by
  classical
  intro η hη hη'
  obtain ⟨C,hC,hc⟩ := choices (show 0 < η ^ 2 / 32 by positivity) (by nlinarith)
  refine ⟨2+2*C,by linarith,?_⟩
  intro n L R X Y U V _ _ _ _ _ _ _ _ w e
  obtain ⟨I,A,B,_,_,_,f,g,hi,hf,hg,hfc,hgc,ho⟩ := frame_split w e
  have hid := index_positive (f default) (g default) (ho default default).1
  choose a b hab using fun x => axes (f x)
  choose r t hrt using fun y => axes (g y)
  let F := fun x => turn (f x) (unitIso (a x)) (unitIso (b x))
  let G := fun y => turn (g y) (unitIso (r y)) (unitIso (t y))
  have hF : ∀ x, Thin (F x) := fun x => turn_thin (hf x) _ _
  have hG : ∀ y, Thin (G y) := fun y => turn_thin (hg y) _ _
  have hFc : Consistent F := turn_consistent hfc _ _
  have hGc : Consistent G := turn_consistent hgc _ _
  have hm (x y : Word n) : mass (Flat.join (F x) (G y)) = 1 := by
    unfold F G
    rw [join_turn, process_mass, (ho x y).1]
  have hu (x y : Word n) : (∑ u, ∑ i, edge (F x) (G y) u i) = 1 :=
    (join_mass _ _).symm.trans (hm x y)
  have hv (y x : Word n) : (∑ v, ∑ j, edge (G y) (F x) v j) = 1 :=
    (edge_symm _ _).trans (hu x y)
  obtain ⟨D,hD,d,z,hz,hd,hdr⟩ := hc n I Q U A Unit V B hid (by simp [Q]) F G hF hG hGc hab hu
  obtain ⟨E,hE,k,o,ho',hk,hkr⟩ := hc n I Unit V B Q U A hid (by simp) G F hG hF hFc hrt hv
  have : NeZero D := ⟨by omega⟩
  have : NeZero E := ⟨by omega⟩
  let P := fun x => (d x).spread (F x)
  let R' := fun y => (k y).spread (G y)
  refine ⟨Fin D, Fin E, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x y => present (Flat.join (P x) (R' y)), ?_, ?_⟩
  · dsimp only
    rw [← hi]
    refine prepare hC hid P R' ?_ ?_ ?_
    · simpa only [Fintype.card_fin] using hd
    · simpa only [Fintype.card_fin] using hk
    · exact fun x y => ((d x).spread_mass (k y) (F x) (G y)).trans (hm x y)
  · intro x y
    have hh := (d x).spread_close (k y) (hz x) (ho' y) (hm x y) hη (hdr x y) (hkr y x)
    have hw : value (Flat.join (F x) (G y)) = optimal w e x y :=
      (join_turn_value _ _ _ _ _ _).trans (ho x y).2
    rw [present_best, ← hw]
    exact hh

end
end QuantumCDS
end


-- Quantum/Budget.lean

section

namespace QuantumCDS

noncomputable section

open Real Filter

theorem budget_scale (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : Scale n (budget n u) := by
  have hh : 0 ≤ Real.logb 2 ((n:ℝ)+2) := logb_nonneg (by norm_num) (by linarith)
  unfold budget Scale
  constructor <;> linarith

theorem overhead_small {δ : ℝ} (hd : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 + Real.logb 2 ((n:ℝ)+2) ≤ δ * Real.sqrt n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
    (show 0 < δ * Real.log 2 / 4 by positivity)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.1 he
  obtain ⟨k,hk⟩ := exists_nat_ge x₀
  refine ⟨max 1 k, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
  have hn2 : x₀ ≤ (n:ℝ)+2 := by
    have := hk.trans (Nat.cast_le.mpr (le_of_max_le_right hn))
    linarith
  have h := h₀ _ hn2
  have hlog := Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ (n:ℝ)+2)
  simp only [Real.norm_eq_abs, abs_of_pos (hl.trans_le hlog), ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hs : Real.sqrt ((n:ℝ)+2) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  have h' := h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [Real.logb, ← le_sub_iff_add_le', div_le_iff₀ hl]
  linarith

def CostBound (cost : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U]
    [Fintype V], ℝ) : Prop :=
  ∀ g : ℝ, 0 < g → ∃ d : ℝ, 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ |bias (optimal w e)| → d * Real.sqrt n ≤ cost L R U V

theorem cost_bound (hr : RecoveryBound)
    (cost : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U] [Fintype V], ℝ)
    (hnn : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U] [Fintype V],
      0 ≤ cost L R U V) (hp : Preparation cost) : CostBound cost := by
  intro g hg
  let η := min (g/2) (1/20)
  obtain ⟨c,hc,H⟩ := hp η (by unfold η; positivity)
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨d,hd,m,hrec⟩ := hr (g/2) c (by positivity) hc
  obtain ⟨k,hk⟩ := overhead_small (δ := d/2) (by positivity)
  refine ⟨d/2, by positivity, max k m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  obtain ⟨A,B,_,_,_,_,M,hm,hgood⟩ := H n L R X Y U V w e
  have hst := bias_lipschitz hgood
  have htest : g / 2 ≤ |bias (fun x y => best (M x y))| := by
    have := abs_sub_abs_le_abs_sub (bias (optimal w e)) (bias (fun x y => best (M x y)))
    rw [abs_sub_comm] at hst
    linarith only [h, this, hst, show η ≤ g / 2 from min_le_left _ _]
  have hl := hrec n (le_of_max_le_right hn) _ (budget_scale n (hnn L R U V)) A B M hm htest
  unfold budget at hl
  linarith only [hl, hk n (le_of_max_le_left hn)]

theorem log_card_nonneg (I : Type) [Fintype I] : 0 ≤ logb 2 (Fintype.card I) := by
  by_cases h : Fintype.card I = 0
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero h)

theorem dimension_of_recovery (hr : RecoveryBound)
    (hp : PriorPreparation) (hm : MessagePreparation) : DimensionBound := by
  intro g hg
  obtain ⟨a,ha,k,hk⟩ := cost_bound hr (fun L R _ _ => width L R)
    (fun L R _ _ _ _ _ _ => le_min (log_card_nonneg L) (log_card_nonneg R)) hp g hg
  obtain ⟨b,hb,m,hm'⟩ := cost_bound hr (fun _ _ U V => communication U V)
    (fun _ _ U V _ _ _ _ => add_nonneg (log_card_nonneg U) (log_card_nonneg V)) hm g hg
  refine ⟨min a b, lt_min ha hb, max k m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)).trans
            (hk n (le_of_max_le_left hn) L R X Y U V w e h),
         (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)).trans
            (hm' n (le_of_max_le_right hn) L R X Y U V w e h)⟩

end
end QuantumCDS
end


-- Proofs.lean

section

namespace QuantumCDS

theorem dimension_bound : DimensionBound :=
  dimension_of_recovery recovery_bound prior_preparation message_preparation

end QuantumCDS
end

open QuantumCDS

theorem solution : LocalBound := local_of_dimension dimension_bound
