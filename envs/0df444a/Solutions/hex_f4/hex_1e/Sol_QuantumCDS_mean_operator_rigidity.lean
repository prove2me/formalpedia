-- Prove2me | solution 1 for QuantumCDS.mean_operator_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:46:21.182701+00:00
-- url     : https://prove2.me/submissions/8af50a2b-00c0-49b5-b027-452f184a4542

import Definitions.hex_c8.hex_3b.Def_SqrtCDS_Layouts
import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Definitions.hex_d8.hex_1a.Def_SqrtCDS_Tile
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Theorems.hex_f6.hex_24.Thm_QuantumCDS_Geometry_unconditional

-- vendor/OAI/NumberTheory/Transcendence/Tensor/Layout.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

namespace Layout

@[ext]
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl

/-- Change tensor index presentation. -/
def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

variable (L : Layout S X) (M : Layout S Y)

@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl

@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]

end Layout

@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl

@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl

theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl

open Classical

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Price.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X : Type}

namespace Wires

variable (W : Wires S)

end Wires

variable [Dist S]

/-- Upper bound on price per bit to share a label among sites in `A`. -/
structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Layout/Basic.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}

variable {A : I → Type}

variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)

@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩

/-- Support sites can be told apart by their agreement tests. -/
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  ext; exact Iff.rfl

theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e

section

variable {L M N D}

theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h

theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

end

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

end Layout
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}

variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}

variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid

variable [CommMonoid K]

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Pull back along a local map, multiply by a pure tensor and sum out
an index. -/
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id

theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))

theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

/--
If every `U i` is a restriction of the same resource `T`, we can restrict
`T` tensored with a shared control index to the sum.
The control is only needed on the supports of the two layouts.
-/
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · -- The kernels are scalar.
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]

end Layout
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Basic.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]

theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

namespace Wires

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))

theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}

variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩

theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)

theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)

theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z

theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha

theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)

theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

namespace ShortSupply

theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩

theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)

theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

end ShortSupply

theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))

theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp

theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..

theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)

/-- Sum out a whole index, at no extra cost. -/
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)

/-- Contract a wire. -/
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]

/-- Send an index computed locally at s as a parameter to t. -/
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]

end TP

namespace Width

variable {A B : Set S}

theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))

theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X

end Width

/-- If all summands are restrictions of a common resource, add them by
sharing a control index. -/
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Power.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}

variable {p q r d : ℝ}

namespace ShortSupply

theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]

theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]

theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)

theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))

end ShortSupply

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩

/-- Supply along any slope pair on a finite initial segment. -/
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)

theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)

theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)

theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl

/-- Pool equal letters of a word together for supply estimates. -/
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))

theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)

/-- An upper bound from arbitrarily good growing blocks. -/
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Sums.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn

/-- Kraft length of a word is at least log size of its type class. -/
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

variable {S X : Type} [Dist S] {L : Layout S X}

omit [Dist S] in
/-- Products of the same type are mutual restrictions by local permutation. -/
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha

variable [Finite X] {w p q : ℝ}

/-- Assign each summand a length. Pay width times length. -/
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm

/-- Uniform sum bound. -/
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)

theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)

theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])

theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)

theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Shared/ZariskiCurve.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {K ι : Type*} [Field K]

/-- Affine Zariski closure expressed by polynomial equations in the coordinates. -/
def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Shared/PowerSpan.lean

section

section

namespace OAI.NumberTheory.Transcendence

section

variable {K : Type*} [Field K]

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

end

namespace Tensor

variable {ι K : Type} [Field K]

/-- Membership in the affine Zariski closure preserves linear-span constraints
on the coordinates of each tensor power. -/
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Dual/Symmetric.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I K : Type} {n : ℕ}

/-- Symmetry of a tensor, i.e., invariance under permutations of the copies. -/
def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w

theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)

theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'

section Linear

variable [Field K]

def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)

theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T

theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le

open MvPolynomial

end Linear

open Filter

variable [Finite I]

/-- Span compression at arbitrarily small rate. -/
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk

variable {S : Type} [Dist S]

/-- Price sublevels are Zariski closed. -/
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Width.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}

variable [PseudoMetricSpace S]

open scoped Classical

/-- Use sharing on a bigger set of sites (carried as the image of `f`). -/
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)

/-- Relabel injection. -/
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])

theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind

theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)

theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]

namespace SharingCycle

variable {n q : ℕ}

abbrev Label (q : ℕ) := Fin q × Fin q

/-- A position on a line determined by a label. -/
def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val

abbrev Track (n q : ℕ) := Fin ((n+2)*q)

def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩

abbrev Scene (n q : ℕ) := Fin (n+1) → Label q

/-- Nonzero entry of the wire restriction. -/
def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)

/-- Total slope equals final minus initial position. -/
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring

/-- Penalty via local terms. Last two terms are boundary terms. -/
def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))

theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring

theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp

variable (f : Fin (n+1) → S)

theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)

theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]

def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)

theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]

theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last

theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]

end SharingCycle

variable {n : ℕ}

/-- Semiperimeter of a polygon. -/
def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2

theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)

open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)

  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))

  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- Quantum/GeometryRelay.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

noncomputable section

variable {X Y Z R : Type} {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {p q : ℝ} {f : X → Y} {g : X → Z}

def Relay (L : Layout Plane X) (M : Layout Plane Y) (f : X → Y) (p : ℝ) : Prop :=
  ∀ (R : Type) [Finite R] (D : Layout Plane R) (u : R → X), D.Local L u →
    ∀ {a : ℝ} {V : R × Y → ℂ}, TP (D.prod M) V a → TP D (fun r => V (r,f (u r))) (a+p)

lemma relay_local [Finite Y] (h : L.Local M f) : Relay L M f 0 := by
  intro R _ D u hu a V hV
  rw [add_zero]
  exact hV.pull (D.local_id.prod (h.comp hu))

lemma relocate [Finite Y] {s : Plane} (t : Plane) (h : L.At s f) :
    Relay L (Layout.atom t Y) f (dist s t * bits Y) := by
  intro R _ D u hu a V hV
  exact hV.send (s := s) (g := fun r => f (u r)) (fun _ _ h' => h _ _ (hu _ h'))

lemma Relay.pair [Finite Y] [Finite Z] (h : Relay L M f p) (k : Relay L N g q) :
    Relay L (M.prod N) (fun x => (f x,g x)) (p+q) := by
  intro R _ D u hu a V hV
  let V' : (R × Y) × Z → ℂ := fun z => V (z.1.1,z.1.2,z.2)
  have he : TP ((D.prod M).prod N) V' a :=
    hV.pull (M := (D.prod M).prod N) (f := fun z : (R × Y) × Z => (z.1.1,z.1.2,z.2))
      (fun _ _ _ e => ⟨e.1.1,e.1.2,e.2⟩)
  have hr := k _ (D.prod M) (fun z => u z.1) (hu.comp (D.local_fst M)) he
  rw [add_comm p q, ← add_assoc]
  exact h _ D u hu hr

lemma Relay.tp [Finite X] [Finite Y] {T : Y → ℂ} (h : Relay L M f p) (ht : TP M T q) :
    TP L (fun x => T (f x)) (q+p) :=
  h _ L id L.local_id (ht.pull (L.local_snd M))

lemma Relay.gather [Finite X] [Finite Y] {s : Plane}
    (h : Relay L M f p) (hs : ∀ x y, M.rel s x y → x = y) (T : Y → ℂ) :
    TP L (fun x => T (f x)) p := by
  have ht : M.At s T := fun x y h' => congrArg T (hs x y h')
  simpa only [zero_add] using h.tp ht.tp

lemma dist_pt (x y a b : ℝ) :
    dist (pt x y) (pt a b) = Real.sqrt ((x-a)^2+(y-b)^2) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt,Fin.sum_univ_two,Real.dist_eq]

lemma bits_word (m : ℕ) : bits (Word m) = m := by
  simp [bits,Word,Nat.card_eq_fintype_card,Real.logb_pow]

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometrySites.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

open Real Finset

noncomputable section

lemma corner {x w : ℝ} (y : ℝ) (hx : x^2 = (w/2)^2) (hy : y^2 = (1/2:ℝ)^2) :
    dist (pt x y) (pt 0 0) ≤ 1/2+w^2/4 := by
  rw [dist_pt,sub_zero, sub_zero,hx,hy,sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_nonneg (w^2)]⟩

lemma vertical {x y : ℝ} (h : y ≤ x) : dist (pt 0 x) (pt 0 y) = x-y := by
  rw [dist_pt,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq (sub_nonneg.mpr h)]

lemma central_price {m q : ℕ} {w b : ℝ} (hb : 2 ≤ b) (T : Tile m q → ℂ) :
    TP (tile m q w b) T (2*m+b*q+(m:ℝ)*w^2) := by
  let L := tile m q w b
  let o := pt 0 0
  have a : L.At (pt (-w/2) (1/2)) (fun x => x.1.1.1) := fun _ _ h => h.1.1.1 rfl
  have d : L.At (pt (w/2) (1/2)) (fun x => x.1.1.2) := fun _ _ h => h.1.1.2 rfl
  have e : L.At (pt (-w/2) (-1/2)) (fun x => x.1.2.1) := fun _ _ h => h.1.2.1 rfl
  have f : L.At (pt (w/2) (-1/2)) (fun x => x.1.2.2) := fun _ _ h => h.1.2.2 rfl
  have i : L.At (pt 0 (b/2)) (fun x => x.2.1) := fun _ _ h => h.2.1 rfl
  have j : L.At (pt 0 (-b/2)) (fun x => x.2.2) := fun _ _ h => h.2.2 rfl
  have h := (((relocate o a).pair (relocate o d)).pair
    ((relocate o e).pair (relocate o f))).pair ((relocate o i).pair (relocate o j))
  have hs := h.gather (s := o) (fun x y H =>
    Prod.ext (Prod.ext (Prod.ext (H.1.1.1 rfl) (H.1.1.2 rfl))
      (Prod.ext (H.1.2.1 rfl) (H.1.2.2 rfl))) (Prod.ext (H.2.1 rfl) (H.2.2 rfl))) T
  apply hs.mono
  simp only [bits_word,o]
  rw [vertical (by linarith : 0 ≤ b/2),dist_comm (pt 0 (-b/2)), vertical (by linarith : -b/2 ≤ 0)]
  have ha := corner (w := w) (x := -w/2) (1/2) (by ring) rfl
  have hd := corner (w := w) (x := w/2) (1/2) rfl rfl
  have he := corner (w := w) (x := -w/2) (-1/2) (by ring) (by norm_num)
  have hf := corner (w := w) (x := w/2) (-1/2) rfl (by norm_num)
  have hm := Nat.cast_nonneg (α := ℝ) m
  linarith [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hd hm,
    mul_le_mul_of_nonneg_right he hm,mul_le_mul_of_nonneg_right hf hm]

lemma ideal_price {m q : ℕ} {w b : ℝ} (hb : 2 ≤ b) :
    TP (tile m q w b) (ideal m q) (2*m+b*q+(m:ℝ)*w^2) :=
  central_price hb _

lemma width_center {n : ℕ} {A : Set Plane} (c : Plane) (f : Fin (n+1) → Plane)
    {r : ℝ} (he : A ⊆ Set.range f) (hr : ∀ i, dist (f i) c ≤ r) :
    Width A (((n:ℝ)+1)*r) := by
  apply ((width_polygon f).subset he).mono
  have ht (i j) : dist (f i) (f j) ≤ 2*r := by
    linarith [dist_triangle_right (f i) (f j) c, hr i, hr j]
  have hs := sum_le_sum (s := univ) (fun i : Fin n => fun _ => ht i.castSucc i.succ)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold semiPerim
  linarith [ht (Fin.last n) 0]

lemma tile_width {m q : ℕ} {w b : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hb : 2 ≤ b) :
    Width (tile m q w b).supp (10*b) := by
  let f : Fin 6 → Plane := ![pt (-w/2) (1/2), pt (w/2) (1/2),pt (-w/2) (-1/2),
    pt (w/2) (-1/2),pt 0 (b/2),pt 0 (-b/2)]
  have he : (tile m q w b).supp ⊆ Set.range f := by
    rintro s ⟨x,y,h⟩
    by_contra hn
    have H (i) : s ≠ f i := fun e => hn ⟨i,e.symm⟩
    exact h ⟨⟨⟨fun e => (H 0 e).elim,fun e => (H 1 e).elim⟩,
      ⟨fun e => (H 2 e).elim,fun e => (H 3 e).elim⟩⟩,
      ⟨fun e => (H 4 e).elim,fun e => (H 5 e).elim⟩⟩
  have hr (i : Fin 6) : dist (f i) (pt 0 0) ≤ b := by
    have hx : 1/2+w^2/4 ≤ b := by nlinarith
    fin_cases i
    · exact (corner _ (by ring) rfl).trans hx
    · exact (corner _ rfl rfl).trans hx
    · exact (corner _ (by ring) (by norm_num [f])).trans hx
    · exact (corner _ rfl (by norm_num [f])).trans hx
    · change dist (pt 0 (b/2)) _ ≤ b
      rw [vertical (by linarith : 0 ≤ b/2)]
      linarith
    · change dist (pt 0 (-b/2)) _ ≤ b
      rw [dist_comm,vertical (by linarith : -b/2 ≤ 0)]
      linarith
  apply (width_center (n := 5) (pt 0 0) f he hr).mono
  norm_num
  linarith

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryWire.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

open Matrix Real Finset

noncomputable section

lemma connect {X I : Type} [Finite X] [Fintype I] {L : Layout Plane X} (s t : Plane)
    (u v : X → I → ℂ) (hu : L.At s u) (hv : L.At t v) :
    TP L (fun x => ∑ i, u x i * v x i) (dist s t * bits I) := by
  let D := L.prod (Layout.wire s t I)
  have hl : D.At s (fun z => u z.1 z.2.1) :=
    fun x y h => congr (hu _ _ h.1) (h.2.1 rfl)
  have hr : D.At t (fun z => v z.1 z.2.2) :=
    fun x y h => congr (hv _ _ h.1) (h.2.2 rfl)
  simpa only [zero_add,Pi.mul_apply] using (hl.tp.mul hr.tp).trace

/-- The basis of the column space gives exactly rank many terms. -/
lemma decompose {I : Type} [Fintype I] (A : Matrix I I ℂ) :
    ∃ U V : I → Fin A.rank → ℂ, ∀ i j, A i j = ∑ r, U i r * V j r := by
  let S := Submodule.span ℂ (Set.range A.col)
  let a : I → S := fun j => ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let B := Module.finBasis ℂ S
  rw [A.rank_eq_finrank_span_cols]
  refine ⟨fun i r => (B r).val i, fun j r => B.repr (a j) r, fun i j => ?_⟩
  have h := congrArg (fun v : S => v.val i) (B.sum_repr (a j))
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  exact h.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

variable {m q t : ℕ} {I : Type} [Fintype I]

abbrev MatrixTable (m : ℕ) (I : Type) := Word m → Word m → Matrix I I ℂ

def labelled (e : Word q → I) (J : MatrixTable m I) : Tile m q → ℂ :=
  fun (((x,y),(x',y')),(i,j)) => if x = x' ∧ y = y' then J x y (e i) (e j) else 0

abbrev Channel (J : MatrixTable m I) :=
  Σ z : Word m × Word m, Fin (J z.1 z.2).rank

lemma channel_factors (e : Word q → I) (J : MatrixTable m I) :
    ∃ u v : (Word m × Word m) × Word q → Channel J → ℂ, ∀ z : Tile m q,
      labelled e J z = ∑ i, u (z.1.1,z.2.1) i * v (z.1.2,z.2.2) i := by
  choose U V h using fun x y => decompose (J x y)
  refine ⟨fun z i => if z.1 = i.1 then U i.1.1 i.1.2 (e z.2) i.2 else 0,
    fun z i => if z.1 = i.1 then V i.1.1 i.1.2 (e z.2) i.2 else 0,?_⟩
  rintro ⟨⟨⟨x,y⟩,⟨a,b⟩⟩,i,j⟩
  rw [Fintype.sum_sigma, sum_eq_single (x,y)]
  · by_cases h' : x = a ∧ y = b
    · rcases h' with ⟨rfl,rfl⟩
      simp [labelled,h]
    · have h'' : (a,b) ≠ (x,y) := Ne.symm (fun e => h' (Prod.mk.inj e))
      simp [labelled,h',h'']
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

end
end Geometry
end QuantumCDS
end


-- Quantum/Walsh.lean

section

namespace QuantumCDS

noncomputable section

open Finset

open scoped BigOperators

abbrev Cells (n : ℕ) := Word n × Word n

variable {n : ℕ}

lemma walsh_product (x y : Word n) :
    walsh x y = ∏ i, if x i && y i then (-1 : ℝ) else 1 := by
  rw [← prod_filter, prod_const]
  unfold walsh ip
  generalize (univ.filter fun i => x i && y i).card = k
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow]; simp [Nat.even_iff.mp h]
  · rw [h.neg_one_pow]; simp [Nat.odd_iff.mp h]

lemma cells_card (n : ℕ) : Fintype.card (Cells n) = 4^n := by
  simp [Cells,Word,← mul_pow]

lemma mean_expect (f : Word n → Word n → ℝ) :
    mean f = 𝔼 s : Cells n, f s.1 s.2 := by
  rw [Fintype.expect_eq_sum_div_card, cells_card, Fintype.sum_prod_type, mean]
  norm_num

end
end QuantumCDS
end


-- Quantum/LossInterpolation.lean

section

namespace QuantumCDS.Loss

open Finset

noncomputable section

private def Respects (g : ℝ → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x y z : I → ℝ),
    (∀ t : ℝ, 0 ≤ t → ∑ i, min (x i) t ≤ (∑ i, min (y i) t) + ∑ i, min (z i) t) →
    ∑ i, g (x i) ≤ (∑ i, g (y i)) + ∑ i, g (z i)

private lemma extend {g : ℝ → ℝ} (hg : Respects g)
    {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    Respects (fun x => g (min x s) + c * min x t) := by
  intro I _ x y z h
  have h₀ := hg (fun i => min (x i) s) (fun i => min (y i) s) (fun i => min (z i) s)
    (fun u hu => by simpa only [min_assoc] using h (min s u) (le_min hs hu))
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [h₀, mul_le_mul_of_nonneg_left (h t ht) hc]

private lemma interpolant (S : Finset ℝ) (hz : 0 ∈ S) (hn : ∀ x ∈ S, 0 ≤ x)
    (a : ℝ) (hslope : ∀ x ∈ S, ∀ y ∈ S, x < y → a * (Real.sqrt x + Real.sqrt y) ≤ 1) :
    ∃ g : ℝ → ℝ, Respects g ∧ ∀ x ∈ S, g x = Real.sqrt x - a*x := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    let t := S.max' ⟨0,hz⟩
    have ht : t ∈ S := S.max'_mem _
    have ht' : ∀ x ∈ S, x ≤ t := fun x hx => S.le_max' x hx
    by_cases h0 : t = 0
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro I _ x y z h
        simp
      · intro x hx
        have hx0 := le_antisymm ((ht' x hx).trans_eq h0) (hn x hx)
        simp [hx0]
    have ht0 : 0 < t := lt_of_le_of_ne (hn t ht) (Ne.symm h0)
    let T := S.erase t
    have hz' : 0 ∈ T := mem_erase.mpr ⟨Ne.symm h0, hz⟩
    let s := T.max' ⟨0,hz'⟩
    have hs : s ∈ T := T.max'_mem _
    have hs' : ∀ x ∈ T, x ≤ s := fun x hx => T.le_max' x hx
    obtain ⟨hsne, hsS⟩ := mem_erase.mp hs
    have hst := lt_of_le_of_ne (ht' _ hsS) hsne
    have hs0 := hn s hsS
    let b := (Real.sqrt s + Real.sqrt t)⁻¹
    have hp : 0 < Real.sqrt s + Real.sqrt t := by positivity
    have hb : 0 ≤ b := (inv_pos.mpr hp).le
    have hb' : b * (Real.sqrt s + Real.sqrt t) = 1 := inv_mul_cancel₀ hp.ne'
    have hba : a ≤ b := le_of_mul_le_mul_right ((hslope _ hsS _ ht hst).trans_eq hb'.symm) hp
    obtain ⟨g,hg,hge⟩ := ih T (erase_ssubset ht) hz' (fun x hx => hn _ (mem_of_mem_erase hx))
      b (by
        intro x hx y hy _
        exact (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (hs' _ hx))
          (Real.sqrt_le_sqrt ((hs' _ hy).trans hst.le))) hb).trans_eq hb')
    refine ⟨fun x => g (min x s) + (b-a)*min x t, extend hg hs0 ht0.le (sub_nonneg.mpr hba), ?_⟩
    intro x hx
    simp only [min_eq_left (ht' _ hx)]
    by_cases he : x = t
    · rw [he, min_eq_right hst.le, hge _ hs]
      have hsec : b * (t - s) = Real.sqrt t - Real.sqrt s := by
        calc
          _ = b * (Real.sqrt s + Real.sqrt t) * (Real.sqrt t - Real.sqrt s) := by
            rw [mul_assoc, add_comm, ← sq_sub_sq, Real.sq_sqrt ht0.le, Real.sq_sqrt hs0]
          _ = _ := by rw [hb', one_mul]
      linarith only [hsec]
    · have hT : x ∈ T := mem_erase.mpr ⟨he,hx⟩
      rw [min_eq_left (hs' _ hT), hge _ hT]
      ring

lemma sqrt_sums {I : Type} [Fintype I] (x y z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ t : ℝ, 0 ≤ t → ∑ i, min (x i) t ≤ (∑ i, min (y i) t) + ∑ i, min (z i) t) :
    ∑ i, Real.sqrt (x i) ≤ (∑ i, Real.sqrt (y i)) + ∑ i, Real.sqrt (z i) := by
  let S := insert (0 : ℝ) (univ.image x ∪ univ.image y ∪ univ.image z)
  have hn : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    simp only [S, mem_insert, mem_union, mem_image, mem_univ, true_and] at ht
    rcases ht with rfl | ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩)
    · exact le_rfl
    · exact hx i
    · exact hy i
    · exact hz i
  obtain ⟨g,hg,he⟩ := interpolant S (mem_insert_self ..) hn 0 (by simp)
  have he' : ∀ t ∈ S, g t = Real.sqrt t := by simpa using he
  have ex i := he' (x i) (by simp [S])
  have ey i := he' (y i) (by simp [S])
  have ez i := he' (z i) (by simp [S])
  simpa only [ex, ey, ez] using hg x y z h

end
end Loss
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

lemma D_mul (s t : I → ℝ) : D s * D t = D (fun i => s i * t i) := by
  simp [D, diagonal_mul_diagonal]

omit [Fintype I] in
lemma D_add (s t : I → ℝ) : D s + D t = D (fun i => s i + t i) := by
  simp [D, diagonal_add]

omit [Fintype I] in
lemma D_star (s : I → ℝ) : (D s)ᴴ = D s := by
  ext i j
  by_cases h : i = j <;> simp [D, h, Ne.symm]

def V (M : Matrix I I ℂ) : Matrix I I ℂ :=
  (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary

lemma V_star (M : Matrix I I ℂ) : V M * (V M)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

lemma star_V (M : Matrix I I ℂ) : (V M)ᴴ * V M = 1 :=
  Unitary.coe_star_mul_self _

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

lemma loss_nonneg (M : Matrix I I ℂ) : 0 ≤ loss M :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)

lemma loss_smul (c : ℂ) (M : Matrix I I ℂ) : loss (c • M) = Real.sqrt ‖c‖ * loss M := by
  unfold loss
  rw [sum_singular_smul c M Real.sqrt, ← mul_div_assoc, Finset.mul_sum]
  simp only [Real.sqrt_mul (norm_nonneg c)]

lemma loss_one [Nonempty I] : loss (1 : Matrix I I ℂ) = 1 := by
  unfold loss
  rw [sum_singular_of_gram (U := 1) (s := fun _ => 1) (by simp)
    (fun _ => zero_le_one) (by simp [D]) Real.sqrt]
  simp [Fintype.card_ne_zero]

end
end QuantumCDS
end


-- Quantum/LossPolar.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

lemma product {A B : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 := by
  calc
    _ ≤ ‖A‖ * ‖B‖ := l2_opNorm_mul A B
    _ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma entry_re {A : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (i j : I) : (A i j).re ≤ 1 := by
  have hb := (PiLp.norm_apply_le _ i).trans (l2_opNorm_mulVec A (EuclideanSpace.single j 1))
  have hc : ‖A i j‖ ≤ ‖A‖ := by
    simpa [EuclideanSpace.single, mulVec_single_one, col] using hb
  exact (Complex.re_le_norm _).trans (hc.trans ha)

lemma D_norm {s : I → ℝ} (h : ∀ i, |s i| ≤ 1) : ‖D s‖ ≤ 1 := by
  rw [D, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  simpa [Real.norm_eq_abs] using h

lemma norm_of_gram {A : Matrix I I ℂ} (h : ‖Aᴴ * A‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

lemma V_norm (M : Matrix I I ℂ) : ‖V M‖ ≤ 1 := by
  apply norm_of_gram
  rw [star_V]
  simpa [D] using (D_norm (s := fun _ : I => 1) (by simp))

lemma vanishes (M : Matrix I I ℂ) (s : I → ℝ) (h : ∀ i, singular M i * s i = 0) :
    M * V M * D s = 0 := by
  apply conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, D_star, ← mul_assoc, mul_assoc (D s), gram, D_mul, D_mul]
  have hz : (fun i => (s i * singular M i ^ 2) * s i) = (fun _ => (0 : ℝ)) := by
    funext i
    rw [sq, mul_assoc, mul_assoc, h, mul_zero, mul_zero]
  rw [hz]
  simp [D]

def U (M : Matrix I I ℂ) : Matrix I I ℂ :=
  M * V M * D (fun i => (singular M i)⁻¹)

lemma star_U_M (M : Matrix I I ℂ) : (U M)ᴴ * (M * V M) = D (singular M) := by
  rw [U, conjTranspose_mul, D_star, mul_assoc, gram, D_mul]
  congr 1
  funext i
  by_cases h : singular M i = 0
  · simp [h]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

lemma U_norm (M : Matrix I I ℂ) : ‖U M‖ ≤ 1 := by
  apply norm_of_gram
  conv_lhs => arg 1; rhs; unfold U
  rw [← mul_assoc, star_U_M, D_mul]
  apply D_norm
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [mul_inv_cancel₀ h]

lemma U_mul (M : Matrix I I ℂ) : U M * D (singular M) = M * V M := by
  rw [U, mul_assoc, D_mul]
  apply sub_eq_zero.mp
  conv_lhs => rhs; rw [← mul_one (M * V M)]
  rw [← mul_sub]
  have hD : D (fun i => (singular M i)⁻¹ * singular M i) - 1 =
      D (fun i => (singular M i)⁻¹ * singular M i - 1) := by
    conv_lhs => rhs; rw [← diagonal_one]
    simp only [D, diagonal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hD]
  apply vanishes
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [inv_mul_cancel₀ h]

def form (M : Matrix I I ℂ) (s : I → ℝ) : Matrix I I ℂ :=
  U M * D s * (V M)ᴴ

lemma reconstruct (M : Matrix I I ℂ) : form M (singular M) = M := by
  rw [form, U_mul, mul_assoc, V_star, mul_one]

lemma trace_D (s : I → ℝ) (A : Matrix I I ℂ) :
    ((D s * A).trace).re = ∑ i, s i * (A i i).re := by
  simp [D, trace, diag, diagonal_mul, Complex.re_sum]

lemma trace_form_le {M W : Matrix I I ℂ} {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hw : ‖W‖ ≤ 1) : ((W * form M s).trace).re ≤ ∑ i, s i := by
  rw [form, ← mul_assoc, ← mul_assoc, trace_mul_comm _ (V M)ᴴ, ← mul_assoc,
    trace_mul_comm _ (D s), trace_D]
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hs i) ?_
  apply entry_re
  apply product
  · rw [l2_opNorm_conjTranspose]
    exact V_norm M
  · exact product hw (U_norm M)

def polar (M : Matrix I I ℂ) : Matrix I I ℂ := V M * (U M)ᴴ

lemma polar_norm (M : Matrix I I ℂ) : ‖polar M‖ ≤ 1 := by
  apply product (V_norm M)
  rw [l2_opNorm_conjTranspose]
  exact U_norm M

lemma polar_trace (M A : Matrix I I ℂ) :
    ((polar M * M * A).trace).re =
      ∑ i, singular M i * (((V M)ᴴ * A * V M) i i).re := by
  have h : (U M)ᴴ * M = D (singular M) * (V M)ᴴ := by
    rw [← star_U_M, mul_assoc, mul_assoc, V_star, mul_one]
  rw [polar, mul_assoc (V M), h, mul_assoc (V M), trace_mul_comm (V M), mul_assoc,
    mul_assoc, trace_D]
  simp only [mul_assoc]

lemma polar_nuclear (M : Matrix I I ℂ) : ((polar M * M).trace).re = nuclear M := by
  simpa [star_V, nuclear] using polar_trace M 1

end Loss

open Loss

lemma re_trace_mul_le_nuclear {W : Matrix I I ℂ} (hw : ‖W‖ ≤ 1) (M : Matrix I I ℂ) :
    ((W * M).trace).re ≤ nuclear M := by
  simpa only [reconstruct, nuclear] using trace_form_le (M := M) (sn M) hw

lemma nuclear_add_le (A B : Matrix I I ℂ) :
    nuclear (A+B) ≤ nuclear A + nuclear B := by
  have hw := polar_norm (A+B)
  rw [← polar_nuclear (A+B), mul_add, trace_add, Complex.add_re]
  exact add_le_add (re_trace_mul_le_nuclear hw A) (re_trace_mul_le_nuclear hw B)

end
end QuantumCDS
end


-- Quantum/Loss.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

omit [DecidableEq I] in
lemma rank_sum_le (A B : Matrix I I ℂ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma in_basis_norm {A : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (M : Matrix I I ℂ) :
    ‖(V M)ᴴ * A * V M‖ ≤ 1 := by
  apply product _ (V_norm M)
  apply product _ ha
  rw [l2_opNorm_conjTranspose]
  exact V_norm M

/-- A contraction onto the right kernel, with the complementary trace
equal to the rank. -/
lemma kernel (J : Matrix I I ℂ) :
    ∃ Q : Matrix I I ℂ, ‖Q‖ ≤ 1 ∧ ‖1-Q‖ ≤ 1 ∧ J * Q = 0 ∧
      (1-Q).trace.re = J.rank := by
  let h := posSemidef_conjTranspose_mul_self J
  let p : I → ℝ := fun i => if h.isHermitian.eigenvalues i ≠ 0 then 1 else 0
  let q : I → ℝ := fun i => 1 - p i
  have hp (i : I) : p i = 1 ∨ p i = 0 := by unfold p; split <;> simp
  have hn {s : I → ℝ} (hs : ∀ i, |s i| ≤ 1) : ‖V J * D s * (V J)ᴴ‖ ≤ 1 := by
    apply product (product (V_norm J) (D_norm hs))
    rw [l2_opNorm_conjTranspose]
    exact V_norm J
  have hc : 1 - V J * D q * (V J)ᴴ = V J * D p * (V J)ᴴ := by
    apply sub_eq_iff_eq_add.mpr
    rw [← add_mul, ← mul_add, D_add]
    simp [q, D, V_star]
  refine ⟨V J * D q * (V J)ᴴ, hn (fun i => ?_), ?_, ?_, ?_⟩
  · rcases hp i with h | h <;> simp [q, h]
  · rw [hc]
    apply hn
    intro i
    rcases hp i with h | h <;> simp [h]
  · rw [← mul_assoc, ← mul_assoc, vanishes, zero_mul]
    intro i
    by_cases hz : h.isHermitian.eigenvalues i = 0
    · simp [singular, q, p, hz]
    · simp [q, p, hz]
  · rw [hc, trace_mul_cycle, star_V, one_mul, D, trace_diagonal, Complex.re_sum,
      ← rank_conjTranspose_mul_self J, h.isHermitian.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
    simp only [Complex.ofReal_re, p, Finset.sum_boole]

def cap (M : Matrix I I ℂ) (t : ℝ) : ℝ := ∑ i, min (singular M i) t

private lemma weighted_min (s t q : ℝ) (hq : q ≤ 1) (hc : 1 - q ≤ 1) :
    min s t ≤ t * (1 - q) + s * q := by
  have hq0 : 0 ≤ q := by linarith
  calc
    _ = min s t * (1 - q) + min s t * q := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0)

lemma cap_le (J R : Matrix I I ℂ) (t : ℝ) :
    cap (J+R) t ≤ t * J.rank + nuclear R := by
  obtain ⟨Q,hq,hc,hj,ht⟩ := kernel J
  let M := J + R
  let q := (V M)ᴴ * Q * V M
  let p := (V M)ᴴ * (1-Q) * V M
  have hp : p = 1 - q := by
    unfold p q
    rw [mul_sub, mul_one, sub_mul, star_V]
  have htrace : (∑ i, (p i i).re) = (J.rank : ℝ) := by
    have H : p.trace = (1-Q).trace := by
      rw [show p = _ from rfl, trace_mul_cycle, V_star, one_mul]
    rw [← ht, ← H]
    simp [trace, Complex.re_sum]
  have htest : (∑ i, singular M i * (q i i).re) ≤ nuclear R := by
    change (∑ i, singular M i * (((V M)ᴴ * Q * V M) i i).re) ≤ _
    rw [← polar_trace, mul_assoc, show M * Q = R * Q by rw [show M = J+R from rfl,
      add_mul, hj, zero_add], ← mul_assoc, trace_mul_cycle]
    exact re_trace_mul_le_nuclear (product hq (polar_norm M)) R
  calc
    cap M t ≤ ∑ i, (t * (p i i).re + singular M i * (q i i).re) := by
      apply Finset.sum_le_sum
      intro i _
      have hqi : (q i i).re ≤ 1 := entry_re (in_basis_norm hq M) i i
      have hpi : (p i i).re ≤ 1 := entry_re (in_basis_norm hc M) i i
      rw [hp, Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re] at hpi ⊢
      exact weighted_min _ _ _ hqi hpi
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htrace]
      exact add_le_add le_rfl htest

lemma form_rank (M : Matrix I I ℂ) (s : I → ℝ) :
    (form M s).rank ≤ (Finset.univ.filter (fun i => s i ≠ 0)).card := by
  unfold form
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [D, rank_diagonal, Fintype.card_subtype]
  simp

/-- Keeping the large singular values in the rank term attains the bound. -/
lemma split_at (M : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ J R : Matrix I I ℂ, M = J + R ∧ t * J.rank + nuclear R ≤ cap M t := by
  let high := fun i => if t < singular M i then singular M i else 0
  let low := fun i => if t < singular M i then 0 else singular M i
  refine ⟨form M high, form M low, ?_, ?_⟩
  · have hs : (fun i => high i + low i) = singular M := by
      funext i
      unfold high low
      split <;> simp
    rw [form, form, ← add_mul, ← mul_add, D_add, hs]
    exact (reconstruct M).symm
  · have hr : nuclear (form M low) ≤ ∑ i, low i := by
      rw [← polar_nuclear]
      apply trace_form_le _ (polar_norm _)
      intro i
      unfold low
      split
      · exact le_rfl
      · exact sn M i
    refine (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (form_rank M high)) ht)
      hr).trans ?_
    rw [← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases ha : t < singular M i
    · simp [high, low, ha, min_eq_right ha.le, (ht.trans_lt ha).ne']
    · simp [high, low, ha, min_eq_left (le_of_not_gt ha)]

lemma cap_add_le (A B : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    cap (A+B) t ≤ cap A t + cap B t := by
  obtain ⟨J,R,ha,ha'⟩ := split_at A ht
  obtain ⟨K,S,hb,hb'⟩ := split_at B ht
  have hc : A + B = J + K + (R + S) := by rw [ha,hb]; abel
  rw [hc]
  refine (cap_le _ _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (rank_sum_le J K)) ht
  rw [Nat.cast_add] at h
  linarith only [h, nuclear_add_le R S, ha', hb']

end Loss

/-- Rotfel'd subadditivity at exponent one half. -/
lemma loss_add_le (A B : Matrix I I ℂ) : loss (A+B) ≤ loss A + loss B := by
  unfold loss
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Loss.sqrt_sums _ _ _ (Loss.sn (A+B)) (Loss.sn A) (Loss.sn B)
    (fun _ ht => Loss.cap_add_le A B ht)) (Nat.cast_nonneg _)

end
end QuantumCDS
end


-- Quantum/LossTensor.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Kronecker

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace Loss

lemma sums_of_charpoly {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (h : (Aᴴ * A).charpoly = (Bᴴ * B).charpoly) (f : ℝ → ℝ) :
    ∑ i, f (singular A i) = ∑ j, f (singular B j) := by
  have he := congrArg Polynomial.roots h
  rw [(posSemidef_conjTranspose_mul_self A).isHermitian.roots_charpoly_eq_eigenvalues,
    (posSemidef_conjTranspose_mul_self B).isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hh
  exact hh

lemma sums_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (A ⊗ₖ B) i) = ∑ i, ∑ j, f (singular A i * singular B j) := by
  let s := fun i : I × J => singular A i.1 * singular B i.2
  rw [← Fintype.sum_prod_type' (fun i j => f (singular A i * singular B j))]
  apply sum_singular_of_gram (U := V A ⊗ₖ V B) (s := s) _ (fun i => mul_nonneg (sn _ _) (sn _ _))
  · rw [← mul_kronecker_mul, conjTranspose_kronecker, ← mul_kronecker_mul, gram, gram]
    simp [D, diagonal_kronecker_diagonal, s, mul_pow]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, V_star, V_star, one_kronecker_one]

lemma sums_reindex (e : I ≃ J) (A : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (reindex e e A) i) = ∑ j, f (singular A j) := by
  apply sums_of_charpoly
  rw [conjTranspose_reindex]
  exact (congrArg Matrix.charpoly (submatrix_mul_equiv Aᴴ A e.symm e.symm e.symm)).trans
    (charpoly_reindex e (Aᴴ * A))

end Loss

open Loss

lemma loss_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    loss (A ⊗ₖ B) = loss A * loss B := by
  unfold loss
  rw [sums_kronecker A B Real.sqrt, div_mul_div_comm, Fintype.card_prod, Nat.cast_mul]
  simp only [Real.sqrt_mul (sn A _), ← Finset.mul_sum, ← Finset.sum_mul]

lemma loss_reindex (e : I ≃ J) (A : Matrix I I ℂ) :
    loss (reindex e e A) = loss A := by
  rw [loss, sums_reindex, ← Fintype.card_congr e, loss]

end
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

end QuantumCDS
end


-- Quantum/EstimateBounds.lean

section

namespace QuantumCDS.Estimate

open Matrix Finset

open scoped Kronecker

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I]

lemma loss_sum_le (s : Finset J) (M : J → Matrix I I ℂ) :
    loss (∑ j ∈ s, M j) ≤ ∑ j ∈ s, loss (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := loss_smul 0 (0 : Matrix I I ℂ)
    simpa using h.le
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (loss_add_le _ _).trans (add_le_add le_rfl ih)

end
end Estimate
end QuantumCDS
end


-- Quantum/GeometryWords.lean

section

namespace QuantumCDS.Geometry

open Matrix Finset Real

open scoped Kronecker

noncomputable section

variable {n t : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def sectionWord (x : Word (t*n)) (s : Fin t) : Word n :=
  fun i => x (finProdFinEquiv (s,i))

lemma walsh_split (x y : Word (t*n)) :
    walsh x y = ∏ s : Fin t, walsh (sectionWord x s) (sectionWord y s) := by
  simp only [walsh_product]
  rw [← Fintype.prod_prod_type' (fun s i =>
    if sectionWord x s i && sectionWord y s i then (-1:ℝ) else 1)]
  exact (finProdFinEquiv.prod_comp (fun i => if x i && y i then (-1:ℝ) else 1)).symm

def tensor (L : Fin t → Matrix I I ℂ) : Matrix (Fin t → I) (Fin t → I) ℂ :=
  fun x y => ∏ i, L i (x i) (y i)

lemma tensor_loss (L : Fin t → Matrix I I ℂ) :
    loss (tensor L) = ∏ s, loss (L s) := by
  induction t with
  | zero =>
    have he : tensor L = 1 := by
      ext i j
      simp [tensor,Matrix.one_apply,Subsingleton.elim i j]
    rw [he,loss_one]
    simp
  | succ t ih =>
    let e : I × (Fin t → I) ≃ (Fin (t+1) → I) := Fin.consEquiv (fun _ => I)
    have he : tensor L =
        reindex e e (L 0 ⊗ₖ tensor (fun i => L i.succ)) := by
      ext i j
      rw [tensor]
      change (∏ k : Fin (t+1), L k (i k) (j k)) = _
      rw [Fin.prod_univ_succ]
      rfl
    rw [he, loss_reindex,loss_kronecker,ih, Fin.prod_univ_succ]

omit [Fintype I] in
lemma tensor_one (f : Fin t → ℂ) :
    tensor (fun i => f i • (1 : Matrix I I ℂ)) = (∏ i, f i) • 1 := by
  ext i j
  simp only [tensor,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]
  apply congrArg ((∏ k, f k) * ·)
  by_cases h : i = j
  · subst j; rw [Matrix.one_apply_eq]; exact prod_eq_one fun k _ => Matrix.one_apply_eq _
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact prod_eq_zero (mem_univ k) (Matrix.one_apply_ne hk)

def term (L R : Fin t → Matrix I I ℂ) (S : Finset (Fin t)) :=
  tensor fun i => if i ∈ S then R i else L i

omit [Fintype I] [DecidableEq I] in
lemma tensor_expand (L R : Fin t → Matrix I I ℂ) :
    tensor (fun i => R i + L i) = ∑ S ∈ univ.powerset, term L R S := by
  ext i j
  simp only [Matrix.sum_apply, term,tensor,Matrix.add_apply]
  rw [Finset.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_sdiff (subset_univ S),mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [if_neg (mem_sdiff.mp hk).2]
  · exact prod_congr rfl fun k hk => by rw [if_pos hk]

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometrySmall.lean

section

namespace QuantumCDS.Geometry

open Matrix Finset Real

noncomputable section

def keep (t : ℕ) : Finset (Finset (Fin t)) :=
  univ.powerset.filter fun S => S.card ≤ t/65536

lemma cost_keep (t : ℕ) : logb 2 ((keep t).card : ℝ) ≤ t/3000 := by
  let a := (2:ℝ)^16
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hk : 0 < (keep t).card := card_pos.mpr ⟨∅, by simp [keep]⟩
  have he : (∑ S ∈ (univ : Finset (Fin t)).powerset, a⁻¹ ^ S.card) = (a⁻¹+1)^t := by
    have H := Finset.prod_add (fun _ => a⁻¹) (fun _ => (1:ℝ)) (univ : Finset (Fin t))
    simpa using H.symm
  have h : ((keep t).card : ℝ) ≤ a^(t/65536) * (a⁻¹+1)^t := by
    rw [← he,mul_sum]
    calc
      _ = ∑ _ ∈ keep t, (1:ℝ) := by simp
      _ ≤ ∑ S ∈ keep t, a^(t/65536) * a⁻¹ ^ S.card := by
        refine sum_le_sum fun S hS => ?_
        rw [inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
        exact pow_le_pow_right₀ ha (mem_filter.mp hS).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hc : logb 2 (a⁻¹+1) ≤ 1/30000 := by
    rw [logb,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    have ll := log_le_sub_one_of_pos (by positivity : 0 < a⁻¹+1)
    unfold a at *
    linarith [log_two_gt_d9]
  have hw : (↑(t/65536:ℕ) : ℝ) * 65536 ≤ t := by exact_mod_cast Nat.div_mul_le_self t 65536
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h).trans
  rw [logb_mul (by positivity) (by positivity), logb_pow 2 a,logb_pow 2 (a⁻¹+1),
    show logb 2 a = 16 by unfold a; simp [logb_pow]]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) t)]

def tolerance : ℝ := ((2:ℝ)^64)⁻¹ ^ 65536

lemma tol_pos : 0 < tolerance := by unfold tolerance; positivity

lemma tol_le : tolerance ≤ 1 := pow_le_one₀ (by positivity)
  (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

variable {t : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def truncated (L R : Fin t → Matrix I I ℂ) := ∑ S ∈ keep t, term L R S

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryCore.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

open Real Matrix

noncomputable section

abbrev Core (n : ℕ) (A B : Type) :=
  ((Word n × Word n) × (Word n × Word n)) × (A × B) × (A × B)

def center (n : ℕ) (A B : Type) (w : ℝ) : Layout Plane (Core n A B) :=
  let D := (Layout.atom (pt (-w/2) 0) A).prod (Layout.atom (pt (w/2) 0) B)
  ((Layout.wire (pt (-w/2) (1/2)) (pt (w/2) (1/2)) (Word n)).prod
    (Layout.wire (pt (-w/2) (-1/2)) (pt (w/2) (-1/2)) (Word n))).prod (D.prod D)

variable {n t : ℕ} {w : ℝ} {A B : Type}

def middle (M : Table n A B) : Core n A B → ℂ :=
  fun (((x,y),(x',y')),(i,j)) => if x = x' ∧ y = y' then M x y i j else 0

lemma center_width (n : ℕ) (A B : Type) (hw : 0 < w) (hw1 : w ≤ 1) :
    Width (center n A B w).supp 6 := by
  let f : Fin 6 → Plane := ![pt (-w/2) (1/2), pt (w/2) (1/2),pt (-w/2) (-1/2),
    pt (w/2) (-1/2),pt (-w/2) 0,pt (w/2) 0]
  have he : (center n A B w).supp ⊆ Set.range f := by
    rintro s ⟨x,y,h⟩
    by_contra hn
    have H (i) : s ≠ f i := fun e => hn ⟨i,e.symm⟩
    exact h ⟨⟨⟨fun e => (H 0 e).elim,fun e => (H 1 e).elim⟩,
      ⟨fun e => (H 2 e).elim,fun e => (H 3 e).elim⟩⟩,
      ⟨⟨fun e => (H 4 e).elim,fun e => (H 5 e).elim⟩,
        ⟨fun e => (H 4 e).elim,fun e => (H 5 e).elim⟩⟩⟩
  have hr (i : Fin 6) : dist (f i) (pt 0 0) ≤ 1 := by
    fin_cases i <;> norm_num [f,dist_pt,sqrt_le_iff,abs_le] <;> (try constructor) <;> nlinarith
  simpa only [mul_one,Nat.cast_ofNat,show (5:ℝ)+1=6 by norm_num] using width_center (n := 5) (pt 0 0) f he hr

lemma horizontal {r : ℕ} [Fintype A] [Fintype B] {M : Table n A B}
    (h : HasRank M r) (hw : 0 < w) :
    TP (center n A B w) (middle M) (2*n+w*logb 2 (1+(r:ℝ))) := by
  let l := pt (-w/2) 0
  let d := pt (w/2) 0
  let L := center n A B w
  have a : L.At (pt (-w/2) (1/2)) (fun x => x.1.1.1) := fun _ _ H => H.1.1.1 rfl
  have b : L.At (pt (w/2) (1/2)) (fun x => x.1.1.2) := fun _ _ H => H.1.1.2 rfl
  have c : L.At (pt (-w/2) (-1/2)) (fun x => x.1.2.1) := fun _ _ H => H.1.2.1 rfl
  have f : L.At (pt (w/2) (-1/2)) (fun x => x.1.2.2) := fun _ _ H => H.1.2.2 rfl
  have j := (((relocate l a).pair (relocate d b)).pair
    ((relocate l c).pair (relocate d f))).pair (relay_local
      (show L.Local _ Prod.snd from Layout.local_snd _ _))
  obtain ⟨u,v,hh⟩ := h
  let U (z : Core n A B) (k : Fin r) :=
    if z.1.1.1 = z.1.2.1 then u z.1.1.1 z.2.1.1 z.2.2.1 k else 0
  let V (z : Core n A B) (k : Fin r) :=
    if z.1.1.2 = z.1.2.2 then v z.1.1.2 z.2.1.2 z.2.2.2 k else 0
  have hp := j.tp (connect l d U V
    (fun x y H => by
      unfold U
      rw [H.1.1.1 rfl,H.1.2.1 rfl,H.2.1.1 rfl,H.2.2.1 rfl])
    (fun x y H => by
      unfold V
      rw [H.1.1.2 rfl,H.1.2.2 rfl,H.2.1.2 rfl,H.2.2.2 rfl]))
  apply TP.mono (hp.congr (T' := middle M) ?_)
  · have hl : bits (Fin r) ≤ logb 2 (1+(r:ℝ)) := by
      rw [bits_eq, Fintype.card_fin]
      by_cases hr : r = 0
      · simp [hr]
      exact logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hd : dist l d = w := by
      rw [show l = pt (-w/2) 0 from rfl,show d = pt (w/2) 0 from rfl,dist_pt]
      convert sqrt_sq hw.le using 2
      ring
    rw [hd]
    norm_num [l,d,bits_word,dist_pt,Real.sqrt_div]
    linarith [mul_le_mul_of_nonneg_left hl hw.le]
  · rintro ⟨⟨⟨x,y⟩,⟨x',y'⟩⟩,⟨i,k⟩,j',s⟩
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [middle,hx,hy,U,V,hh]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def target (n : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : Table n A B :=
  fun x y => (walsh x y : ℂ) • 1

lemma middle_target (n : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (w : ℝ) : TP (center n A B w) (middle (target n A B)) (2*n+(n:ℝ)*w^2) := by
  let L := center n A B w
  let dummy : Word 0 := fun _ => false
  let f (z : Core n A B) : Tile n 0 := (z.1,dummy,dummy)
  have he : L.Local (tile n 0 w 2) f := fun _ _ _ h => ⟨h.1,fun _ => rfl,fun _ => rfl⟩
  have ha : L.At (pt (-w/2) 0) (fun z => if z.2.1.1 = z.2.2.1 then (1:ℂ) else 0) :=
    fun _ _ H => by dsimp only; rw [H.2.1.1 rfl,H.2.2.1 rfl]
  have hb : L.At (pt (w/2) 0) (fun z => if z.2.1.2 = z.2.2.2 then (1:ℂ) else 0) :=
    fun _ _ H => by dsimp only; rw [H.2.1.2 rfl,H.2.2.2 rfl]
  have h := ((ideal_price (le_refl 2)).pull he).mul (ha.tp.mul hb.tp)
  simp only [Nat.cast_zero,mul_zero,add_zero] at h
  apply h.congr
  rintro ⟨⟨⟨x,y⟩,⟨a,b⟩⟩,⟨i,k⟩,j,l⟩
  simp only [middle,target,f,ideal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Prod.mk.injEq, and_true]
  split_ifs <;> simp_all

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma middle_sub (L R : Table n A B) : middle (L-R) = middle L - middle R := by
  funext z
  simp only [middle,Pi.sub_apply,Matrix.sub_apply]
  split <;> simp

lemma middle_error {M : Table n A B} (hw : 0 < w) (hw1 : w ≤ 1) (hn : (n:ℝ)*w^2 = 1)
    (h : TP (center n A B w) (middle M) (2*n+1/1000)) :
    TP (center n A B w) (middle (target n A B-M)) (2*n+7) := by
  rw [middle_sub]
  apply ((middle_target n A B w).sub h (center_width _ _ _ hw hw1)).mono
  rw [hn]
  rw [max_eq_left (by linarith : 2*(n:ℝ)+1/1000 ≤ 2*n+1)]
  linarith

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryRetain.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

open Real Matrix Finset

noncomputable section

variable {n t : ℕ} {A B : Type} {w : ℝ}

abbrev ArrayIndex (t : ℕ) (A B : Type) := Fin t → A × B

abbrev ArrayCore (n t : ℕ) (A B : Type) := Core (t*n) (Fin t → A) (Fin t → B)

def row (x : Word (t*n)) (s : Fin t) : Word n := sectionWord x s

def part (i : Fin t) (z : ArrayCore n t A B) : Core n A B :=
  (((row z.1.1.1 i,row z.1.1.2 i),(row z.1.2.1 i,row z.1.2.2 i)),
    ((z.2.1.1 i,z.2.1.2 i),(z.2.2.1 i,z.2.2.2 i)))

lemma part_local (i : Fin t) :
    (center (t*n) (Fin t → A) (Fin t → B) w).Local (center n A B w) (part i) := by
  intro s x y h
  exact ⟨⟨⟨fun e => congrArg (fun z => row z i) (h.1.1.1 e),
      fun e => congrArg (fun z => row z i) (h.1.1.2 e)⟩,
    ⟨fun e => congrArg (fun z => row z i) (h.1.2.1 e),
      fun e => congrArg (fun z => row z i) (h.1.2.2 e)⟩⟩,
    ⟨⟨fun e => congrFun (h.2.1.1 e) i,fun e => congrFun (h.2.1.2 e) i⟩,
      ⟨fun e => congrFun (h.2.2.1 e) i,fun e => congrFun (h.2.2.2 e) i⟩⟩⟩

def pack (z : (Fin t → A) × (Fin t → B)) : ArrayIndex t A B := fun i => (z.1 i,z.2 i)

def factors (M : Table n A B) (x y : Word (t*n)) (s : Fin t) :=
  M (row x s) (row y s)

def bundle (M : MatrixTable (t*n) (ArrayIndex t A B)) (z : ArrayCore n t A B) : ℂ :=
  if z.1.1.1 = z.1.2.1 ∧ z.1.1.2 = z.1.2.2 then
    M z.1.1.1 z.1.1.2 (pack z.2.1) (pack z.2.2) else 0

def factor (M R : Table n A B) (S : Finset (Fin t)) (i : Fin t) :=
  if i ∈ S then R else M

lemma row_ext {x y : Word (t*n)} (h : ∀ i : Fin t, row x i = row y i) : x = y := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact congrFun (h i) j

lemma bundle_term (M R : Table n A B) (S : Finset (Fin t)) (z : ArrayCore n t A B) :
    bundle (n := n) (fun x y => term (factors M x y) (factors R x y) S) z =
    ∏ i, middle (factor M R S i) (part i z) := by
  unfold bundle
  split
  · next h =>
      dsimp only [term,tensor]
      apply prod_congr rfl
      intro i _
      simp only [factors,pack,part,middle,h.1,h.2, and_self,↓reduceIte]
      by_cases hi : i ∈ S <;> simp [factor,hi]
  · next h =>
      have hn : ∃ i : Fin t, ¬ (row z.1.1.1 i = row z.1.2.1 i ∧
          row z.1.1.2 i = row z.1.2.2 i) := by
        by_contra! he
        exact h ⟨row_ext fun i => (he i).1,row_ext fun i => (he i).2⟩
      obtain ⟨i,hi⟩ := hn
      exact (prod_eq_zero (mem_univ i) (by simp [middle,part,hi])).symm

def mainPart (M R : Table n A B) (t : ℕ) : MatrixTable (t*n) (ArrayIndex t A B) :=
  fun x y => truncated (factors M x y) (factors R x y)

lemma bundle_sum (M R : Table n A B) (z : ArrayCore n t A B) :
    bundle (n := n) (mainPart M R t) z =
      ∑ S ∈ keep t, ∏ i, middle (factor M R S i) (part i z) := by
  simp_rw [← bundle_term M R _ z]
  simp only [bundle,mainPart,truncated,Matrix.sum_apply]
  split <;> simp

variable [Fintype A] [Fintype B]

lemma retained {M R : Table n A B} (t : ℕ) (hw : 0 < w) (hw1 : w ≤ 1)
    (hl : TP (center n A B w) (middle M) (2*n+1/1000))
    (hr : TP (center n A B w) (middle R) (2*n+7)) :
    TP (center (t*n) (Fin t → A) (Fin t → B) w) (bundle (n := n) (mainPart M R t))
      (2*((t:ℝ)*n)+t/100) := by
  let L := center (t*n) (Fin t → A) (Fin t → B) w
  let W (S : Finset (Fin t)) (z : ArrayCore n t A B) :=
    ∏ i, middle (factor M R S i) (part i z)
  have he (S) (hs : S ∈ keep t) : TP L (W S) (2*((t:ℝ)*n)+t/200) := by
    let a (i : Fin t) : ℝ := 2*n+1/1000 + if i ∈ S then 7 else 0
    have h (i : Fin t) : TP L (fun z => middle (factor M R S i) (part i z)) (a i) := by
      by_cases hi : i ∈ S
      · simp only [factor,hi,↓reduceIte,a]
        exact (hr.pull (part_local i)).mono (by linarith)
      · simp only [factor,hi,↓reduceIte,a,add_zero]
        exact hl.pull (part_local i)
    apply (TP.prod (s := univ) (fun i _ => h i)).mono
    have hg : (S.card:ℝ)*65536 ≤ t := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).mp (mem_filter.mp hs).2
    simp only [a,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_mem,
      univ_inter]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  apply ((TP.sum_finset (center_width _ _ _ hw hw1) he).congr
    (fun z => (bundle_sum M R z).symm)).mono
  linarith [cost_keep t,Nat.cast_nonneg (α := ℝ) t]

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryExtend.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

open Real Matrix

noncomputable section

variable {n t q : ℕ} {w b : ℝ} {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma extend {a : ℝ} (e : Word q → ArrayIndex t A B)
    (P : MatrixTable (t*n) (ArrayIndex t A B))
    (h : TP (center (t*n) (Fin t → A) (Fin t → B) w) (bundle (n := n) P) a) :
    TP (tile (t*n) q w b) (labelled e P)
      (a + √(b^2+w^2) * (t * bits (A × B))) := by
  let L := tile (t*n) q w b
  let l := pt (-w/2) 0
  let r := pt (w/2) 0
  have ha : L.At (pt 0 (b/2)) (fun z i => (e z.2.1 i).1) := fun x y h' => by
    dsimp only; rw [h'.2.1 rfl]
  have hb : L.At (pt 0 (b/2)) (fun z i => (e z.2.1 i).2) := fun x y h' => by
    dsimp only; rw [h'.2.1 rfl]
  have hc : L.At (pt 0 (-b/2)) (fun z i => (e z.2.2 i).1) := fun x y h' => by
    dsimp only; rw [h'.2.2 rfl]
  have hd : L.At (pt 0 (-b/2)) (fun z i => (e z.2.2 i).2) := fun x y h' => by
    dsimp only; rw [h'.2.2 rfl]
  have hr := (relay_local (show L.Local _ Prod.fst from Layout.local_fst _ _)).pair
    (((relocate l ha).pair (relocate r hb)).pair ((relocate l hc).pair (relocate r hd)))
  have he := hr.tp h
  apply he.mono
  have hd' (x y : ℝ) (hx : x^2 = (w/2)^2) (hy : y^2 = (b/2)^2) :
      dist (pt 0 y) (pt x 0) = √(b^2+w^2)/2 := by
    rw [dist_pt,zero_sub,sub_zero,neg_sq,hx,hy,
      show (w/2)^2+(b/2)^2 = (b^2+w^2)/2^2 by ring,Real.sqrt_div (by positivity),
      sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  simp only [l,r,hd' (-w/2) (b/2) (by ring) rfl,hd' (w/2) (b/2) rfl rfl,
    hd' (-w/2) (-b/2) (by ring) (by ring),hd' (w/2) (-b/2) rfl (by ring),
    bits_fun,Nat.card_fin,bits_prod]
  exact le_of_eq (by ring)

lemma wire_budget {d : ℝ} (hd : 0 ≤ d) (hb : 2 + 1000*d ≤ b)
    (hw : 0 < w) (hw1 : w ≤ 1) (hq : (t:ℝ)*d ≤ q+1)
    (ht : 10000*b ≤ t) :
    √(b^2+w^2) * (t*d) ≤ b*q + (t:ℝ)/100 := by
  have hb' : 0 < b := by linarith
  have hs : √(b^2+w^2) ≤ b+1/b := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq]
    have h : b*(1/b) = 1 := by field_simp
    nlinarith [sq_nonneg (1/b)]
  have he : 1/b*d ≤ 1/1000 := by
    rw [one_div, inv_mul_eq_div,div_le_iff₀ hb']
    linarith
  have hn := Nat.cast_nonneg (α := ℝ) t
  apply (mul_le_mul_of_nonneg_right hs (mul_nonneg hn hd)).trans
  linarith [mul_le_mul_of_nonneg_left hq hb'.le, mul_le_mul_of_nonneg_left he hn]

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometrySplit.lean

section

namespace QuantumCDS.Geometry

open Matrix Finset Real Loss

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

lemma truncate_loss (M : Matrix I I ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ J : Matrix I I ℂ, a * J.rank ≤ ∑ i, √(singular M i) ∧
      (∑ i, ∑ j, ‖(M-J) i j‖^2) ≤ (Fintype.card I : ℝ)*(a^2)^2 := by
  let high (i : I) := if a^2 < singular M i then singular M i else 0
  let low (i : I) := if a^2 < singular M i then 0 else singular M i
  let mask (i : I) : ℝ := if a^2 < singular M i then 0 else 1
  let J := form M high
  refine ⟨J,?_,?_⟩
  · have hr : (J.rank : ℝ) ≤ ((univ.filter (fun i => high i ≠ 0)).card : ℝ) :=
      Nat.cast_le.mpr (form_rank M high)
    apply (mul_le_mul_of_nonneg_left hr ha.le).trans
    rw [← sum_boole, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : a^2 < singular M i
    · have h0 := lt_trans (sq_pos_of_pos ha) h
      simpa [high,h,h0.ne'] using (Real.le_sqrt_of_sq_le h.le)
    · simp [high,h,Real.sqrt_nonneg]
  have hsub : M-J = form M low := by
    have hs : (fun i => low i + high i) = singular M := by
      funext i
      unfold low high
      split <;> simp
    apply sub_eq_iff_eq_add.mpr
    rw [show J = form M high from rfl,form,form,← add_mul,← mul_add,D_add,hs]
    exact (reconstruct M).symm
  have he : (M-J) * V M = M * V M * D mask := by
    have hs : (fun i => singular M i * mask i) = low := by
      funext i
      unfold low mask
      split <;> simp
    rw [hsub,form,mul_assoc,star_V,mul_one,← U_mul, mul_assoc,D_mul,hs]
  have hg : ((M-J) * V M)ᴴ * ((M-J) * V M) = D (fun i => low i ^ 2) := by
    rw [he,conjTranspose_mul,D_star,← mul_assoc,mul_assoc (D mask),Loss.gram,D_mul,D_mul]
    congr 1
    funext i
    unfold mask low
    split <;> simp
  have hn (i) : 0 ≤ low i := by unfold low; split <;> simp [sn]
  rw [← singular_sum_sq, sum_singular_of_gram (V_star M) hn hg (fun x => x^2)]
  have hs : ∀ i, low i ^ 2 ≤ (a ^ 2) ^ 2 := by
    intro i
    refine pow_le_pow_left₀ (hn _) ?_ 2
    unfold low
    split <;> [positivity; linarith]
  simpa using sum_le_sum (s := univ) (fun i _ => hs i)

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryCombine.lean

section

namespace QuantumCDS.Geometry

open Matrix Real Finset

noncomputable section

variable {n t : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty A] [Nonempty B]

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
lemma target_product (x y : Word (t*n)) :
    tensor (factors (target n A B) x y) = (walsh x y : ℂ) • 1 := by
  unfold factors target row
  rw [tensor_one,walsh_split (t := t) (n := n),Complex.ofReal_prod]

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryVertical.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

open Real Finset

noncomputable section

lemma slope {x y u w : ℝ} (hx : x^2 = (w/2)^2) (hy : (y-u)^2 = (1/4:ℝ)^2) :
    dist (pt x y) (pt 0 u) ≤ 1/4+w^2/2 := by
  rw [dist_pt,sub_zero,hx,hy,sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_nonneg (w^2)]⟩

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryEnergy.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

open Real Matrix Finset

noncomputable section

variable {m q : ℕ} {I : Type} [Fintype I]

lemma binary_index (I : Type) [Fintype I] [Nonempty I] :
    ∃ (q : ℕ) (e : Word q → I), Function.Injective e ∧ Fintype.card I < 2^(q+1) ∧
      bits I ≤ q+1 := by
  let q := Nat.log 2 (Fintype.card I)
  have he : Fintype.card (Word q) ≤ Fintype.card I := by
    simpa [Word,q] using Nat.pow_log_le_self 2 (Fintype.card_pos (α := I)).ne'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have hd : Fintype.card I < 2^(q+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨q,e,e.injective,hd,(bits_le_iff _ _).mpr ?_⟩
  have h : (Fintype.card I : ℝ) ≤ 2^(q+1:ℕ) := by exact_mod_cast hd.le
  simpa only [← rpow_natCast, Nat.cast_add, Nat.cast_one] using h

omit [Fintype I] in
lemma energy_labelled (e : Word q → I) (J : MatrixTable m I) :
    Robust.energy (labelled e J) =
      ∑ x, ∑ y, ∑ i, ∑ j, ‖J x y (e i) (e j)‖^2 := by
  rw [Robust.energy,Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (x,y)]
  · simp [labelled,Fintype.sum_prod_type]
  · rintro ⟨a,b⟩ _ h
    have hh : ¬ (x=a ∧ y=b) := fun hx => h (Prod.ext hx.1.symm hx.2.symm)
    simp [labelled,hh]
  · simp

omit [Fintype I] in
lemma energy_on [DecidableEq I] (e : Word q → I) (he : Function.Injective e) (m : ℕ) :
    labelled e (fun x y : Word m => (walsh x y : ℂ) • 1) = ideal m q := by
  funext z
  simp only [labelled,ideal,Matrix.smul_apply,Matrix.one_apply,he.eq_iff,smul_eq_mul]
  split_ifs <;> simp_all

lemma energy_ideal (m q : ℕ) :
    Robust.energy (ideal m q) = ∑ _ : Word m, ∑ _ : Word m, (Fintype.card (Word q) : ℝ) := by
  rw [← energy_on id Function.injective_id m,energy_labelled]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  cases h : ip x y <;> simp [Matrix.one_apply,walsh,h,apply_ite norm,ite_pow]

lemma sum_inj {K : Type} [Fintype K] (e : K → I) (he : Function.Injective e)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) : ∑ i, f (e i) ≤ ∑ j, f j := by
  classical
  rw [← sum_image he.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf j

lemma energy_bound (e : Word q → I) (he : Function.Injective e)
    (hd : Fintype.card I < 2^(q+1)) (F : MatrixTable m I)
    (hf : ∀ x y, (∑ i, ∑ j, ‖F x y i j‖^2) ≤ (Fintype.card I : ℝ)*(((2:ℝ)^40)⁻¹)^2) :
    Robust.energy (labelled e F) ≤ (((2:ℝ)^32)⁻¹)^2 * Robust.energy (ideal m q) := by
  have hc : (Fintype.card I : ℝ) ≤ (Fintype.card (Word q):ℝ)*2 := by
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [pow_succ] at hd
    exact_mod_cast hd.le
  rw [energy_labelled,energy_ideal,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h := sum_inj e he (fun i => ∑ j, ‖F x y i j‖^2) (fun _ => by positivity)
  have hg (i : Word q) := sum_inj e he (fun j => ‖F x y (e i) j‖^2) (fun _ => sq_nonneg _)
  apply (sum_le_sum (s := univ) (fun i _ => hg i)).trans
  apply (h.trans (hf x y)).trans
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Word q))]

end
end Geometry
end QuantumCDS
end


-- Quantum/Rigidity.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS

open Real Matrix QuantumCDS.Geometry Finset

open scoped BigOperators

noncomputable section

namespace Geometry

variable {n t : ℕ}

private lemma independent_blocks (f : Fin t → Cells n → ℝ) :
    (𝔼 z : Cells (t*n), ∏ i : Fin t, f i (row z.1 i, row z.2 i)) =
    ∏ i : Fin t, 𝔼 z : Cells n, f i z := by
  let e : Cells (t*n) → Fin t → Cells n := fun z i => (row z.1 i, row z.2 i)
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun z u h => Prod.ext (row_ext (t := t) (n := n) fun i =>
      congrArg Prod.fst (congrFun h i)) (row_ext (t := t) (n := n) fun i =>
      congrArg Prod.snd (congrFun h i)), ?_⟩
    rw [Fintype.card_fun, Fintype.card_fin, cells_card, cells_card,
      Nat.mul_comm t, pow_mul]
  let E := Equiv.ofBijective e he
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin, Fintype.prod_sum]
  have hc : Fintype.card (Cells (t*n)) = Fintype.card (Cells n) ^ t := by
    rw [cells_card,cells_card,Nat.mul_comm t,pow_mul]
  rw [hc,Nat.cast_pow]
  exact congrArg (· / (Fintype.card (Cells n) : ℝ)^t)
    (E.sum_comp (fun a => ∏ i, f i (a i)))

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private lemma mean_term {M R : Table n A B}
    (hl : (𝔼 z : Cells n, loss (M z.1 z.2)) ≤ 2)
    (hr : (𝔼 z : Cells n, loss (R z.1 z.2)) ≤ tolerance)
    {S : Finset (Fin t)} (hS : S ∉ keep t) :
    (𝔼 z : Cells (t*n), loss (term (factors M z.1 z.2) (factors R z.1 z.2) S)) ≤
      (2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t := by
  let f (i : Fin t) (z : Cells n) :=
    loss (if i ∈ S then R z.1 z.2 else M z.1 z.2)
  have hs : t ≤ 65536 * S.card := by simp [keep] at hS; omega
  have hd : tolerance^S.card ≤ ((2:ℝ)^64)⁻¹ ^ t := by
    rw [tolerance,← pow_mul]
    exact pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hs
  simp only [term,tensor_loss,factors]
  rw [independent_blocks f]
  calc
    _ ≤ ∏ i : Fin t, ((2:ℝ) * (if i ∈ S then tolerance else 1)) := by
      refine prod_le_prod (fun _ _ => expect_nonneg fun _ _ => loss_nonneg _) fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [f, hi, ↓reduceIte]
        linarith [tol_pos]
      · simpa only [f,hi,↓reduceIte,mul_one] using hl
    _ = (2:ℝ)^t * tolerance^S.card := by
      rw [prod_mul_distrib,prod_ite_mem]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

variable [Nonempty A] [Nonempty B]

private lemma mean_accumulated {M : Table n A B}
    (hm : mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ tolerance) :
    mean (fun x y : Word (t*n) => loss ((walsh x y : ℂ) • 1 -
      mainPart M (target n A B-M) t x y)) ≤ ((2:ℝ)^62)⁻¹ ^ t := by
  let R := target n A B - M
  rw [mean_expect] at hm ⊢
  have he : (𝔼 z : Cells n, loss (R z.1 z.2)) ≤ tolerance := by
    apply le_trans _ hm
    refine expect_le_expect fun z _ => ?_
    have hg : R z.1 z.2 = (-1:ℂ) • (M z.1 z.2 - (walsh z.1 z.2 : ℂ) • 1) := by
      simp [R,target]
    rw [hg, loss_smul]
    simp
  have hl : (𝔼 z : Cells n, loss (M z.1 z.2)) ≤ 2 := by
    calc
      _ ≤ 𝔼 z : Cells n, (loss (M z.1 z.2 - (walsh z.1 z.2 : ℂ) • 1) + 1) := by
        refine expect_le_expect fun ⟨x,y⟩ _ => ?_
        have hw : ‖(walsh x y : ℂ)‖ = 1 := by unfold walsh; split <;> simp
        have hh := loss_add_le (M x y - (walsh x y : ℂ) • 1) ((walsh x y : ℂ) • 1)
        rw [sub_add_cancel, loss_smul,loss_one,hw,sqrt_one,one_mul] at hh
        exact hh
      _ ≤ 2 := by rw [expect_add_distrib,Fintype.expect_const]; linarith [tol_le]
  let D := (univ : Finset (Fin t)).powerset \ keep t
  have hh : keep t ⊆ (univ : Finset (Fin t)).powerset := filter_subset _ _
  have hk : (D.card : ℝ) ≤ (2:ℝ)^t := by
    exact_mod_cast (card_le_card (sdiff_subset (s := (univ : Finset (Fin t)).powerset)
      (t := keep t))).trans_eq (by simp)
  calc
    _ ≤ 𝔼 z : Cells (t*n), ∑ S ∈ D, loss (term (factors M z.1 z.2) (factors R z.1 z.2) S) := by
      refine expect_le_expect fun ⟨x,y⟩ _ => ?_
      have hs : (fun i => factors R x y i + factors M x y i) =
          factors (target n A B) x y := by funext i; simp [factors,R]
      dsimp only [mainPart,truncated]
      rw [← target_product (A := A) (B := B) (t := t) (n := n) x y,← hs,tensor_expand,
        ← sum_sdiff_eq_sub hh]
      exact Estimate.loss_sum_le _ _
    _ ≤ ∑ _ ∈ D, (2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t := by
      rw [expect_sum_comm]
      exact sum_le_sum fun _ h => mean_term hl he (mem_sdiff.mp h).2
    _ = D.card * ((2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^t * (2^t * ((2:ℝ)^64)⁻¹ ^ t) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow]; congr 1; norm_num

/-- We truncate each block independently. Only the sum of their ranks
matters for the wire that carries the block label and rank index. -/
private lemma mean_split {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ht : 1 ≤ t) (M : MatrixTable m I)
    (h : mean (fun x y => loss (M x y)) ≤ ((2:ℝ)^62)⁻¹ ^ t) :
    ∃ J : MatrixTable m I,
      2^(10*t) * Fintype.card (Channel J) ≤ Fintype.card (Cells m) * Fintype.card I ∧
      ∀ x y, (∑ i, ∑ j, ‖(M x y - J x y) i j‖^2) ≤ (Fintype.card I : ℝ)*
        (((2:ℝ)^40)⁻¹)^2 := by
  choose J hr he using fun x y => truncate_loss (M x y) (show 0 < ((2:ℝ)^20)⁻¹ by positivity)
  refine ⟨J, ?_, fun x y => (he x y).trans_eq (by norm_num)⟩
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hj : ((2:ℝ)^20)⁻¹ * Fintype.card (Channel J) ≤
      (∑ z : Cells m, loss (M z.1 z.2)) * Fintype.card I := by
    unfold Channel
    rw [Fintype.card_sigma, Nat.cast_sum, mul_sum, sum_mul]
    simp only [Fintype.card_fin]
    refine sum_le_sum fun z _ => ?_
    rw [loss,div_mul_cancel₀ _ hn.ne']
    exact hr z.1 z.2
  rw [mean_expect, Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at h
  have hp := hj.trans (mul_le_mul_of_nonneg_right h hn.le)
  rw [inv_pow,inv_mul_eq_div, mul_assoc, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity)] at hp
  have ht' : (2:ℝ)^(10*t) * 2^20 ≤ (2^62)^t := by
    rw [← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hw : (2:ℝ)^(10*t) * Fintype.card (Channel J) ≤
      (Fintype.card (Cells m) : ℝ) * Fintype.card I := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^20)
    linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) (Fintype.card (Channel J)))]
  exact_mod_cast hw

private lemma mean_channel_size {m q : ℕ} {I : Type} [Fintype I] {J : MatrixTable m I}
    (hd : Fintype.card I < 2^(q+1))
    (hr : 2^(10*t) * Fintype.card (Channel J) ≤ Fintype.card (Cells m) * Fintype.card I)
    [Nonempty (Channel J)] :
    bits (Channel J) ≤ 2*m+q+1-10*t := by
  have hc : 2^(10*t)*Fintype.card (Channel J) ≤ 2^(m+m+(q+1)) := by
    apply hr.trans
    rw [cells_card,pow_add,pow_add,← mul_pow]
    exact Nat.mul_le_mul_left _ hd.le
  have h' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at h'
  have hg := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h'
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow,logb_self_eq_one (by norm_num)] at hg
  rw [bits_eq]
  push_cast at hg
  linarith

private lemma mean_vertical_price {m q t : ℕ} {I : Type} [Fintype I] {w b : ℝ}
    (ht : 1 ≤ t) (hw : (m:ℝ)*w^2 ≤ t) (hb : 2 ≤ b)
    (hd : Fintype.card I < 2^(q+1))
    (e : Word q → I) (J : MatrixTable m I)
    (hr : 2^(10*t) * Fintype.card (Channel J) ≤ Fintype.card (Cells m) * Fintype.card I) :
    TP (tile m q w b) (labelled e J) (2*m+b*q) := by
  obtain ⟨u,v,h⟩ := channel_factors e J
  cases isEmpty_or_nonempty (Channel J) with
  | inl hem =>
    have he : labelled e J = 0 := by funext z; simp [h]
    rw [he]
    exact TP.zero _ _
  | inr hne =>
    let L := tile m q w b
    let o := pt 0 (1/4)
    let p := pt 0 (-1/4)
    have a : L.At (pt (-w/2) (1/2)) (fun x => x.1.1.1) := fun _ _ H => H.1.1.1 rfl
    have d : L.At (pt (w/2) (1/2)) (fun x => x.1.1.2) := fun _ _ H => H.1.1.2 rfl
    have c : L.At (pt (-w/2) (-1/2)) (fun x => x.1.2.1) := fun _ _ H => H.1.2.1 rfl
    have f : L.At (pt (w/2) (-1/2)) (fun x => x.1.2.2) := fun _ _ H => H.1.2.2 rfl
    have i : L.At (pt 0 (b/2)) (fun x => x.2.1) := fun _ _ H => H.2.1 rfl
    have j : L.At (pt 0 (-b/2)) (fun x => x.2.2) := fun _ _ H => H.2.2 rfl
    have hR := (((relocate o a).pair (relocate o d)).pair (relocate o i)).pair
      (((relocate p c).pair (relocate p f)).pair (relocate p j))
    have hP := hR.tp (connect o p (fun z => u z.1) (fun z => v z.2)
      (fun x y H => congrArg u (Prod.ext (Prod.ext (H.1.1.1 rfl) (H.1.1.2 rfl)) (H.1.2 rfl)))
      (fun x y H => congrArg v (Prod.ext (Prod.ext (H.2.1.1 rfl) (H.2.1.2 rfl)) (H.2.2 rfl))))
    apply (hP.congr (fun z => (h z).symm)).mono
    simp only [bits_word,o,p]
    rw [vertical (by norm_num : (-1/4:ℝ) ≤ 1/4), vertical (by linarith : 1/4 ≤ b/2),
      dist_comm (pt 0 (-b/2)), vertical (by linarith : -b/2 ≤ -1/4)]
    have ha := slope (w := w) (x := -w/2) (y := 1/2) (u := 1/4) (by ring) (by norm_num)
    have hd' := slope (w := w) (x := w/2) (y := 1/2) (u := 1/4) rfl (by norm_num)
    have he := slope (w := w) (x := -w/2) (y := -1/2) (u := -1/4) (by ring) (by norm_num)
    have hf := slope (w := w) (x := w/2) (y := -1/2) (u := -1/4) rfl (by norm_num)
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hd' hm,
      mul_le_mul_of_nonneg_right he hm,mul_le_mul_of_nonneg_right hf hm,
      mean_channel_size hd hr,show (1:ℝ) ≤ t by exact_mod_cast ht]

private lemma mean_contradiction {n r t : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [Nonempty A] [Nonempty B] {w b : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hn : (n:ℝ)*w^2 = 1) (hb : 2+1000*bits (A × B) ≤ b) (ht : 10000*b ≤ t)
    (M : Table n A B) (hr : HasRank M r)
    (hm : mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ tolerance)
    (hl : w*logb 2 (1+(r:ℝ)) ≤ 1/1000) : False := by
  let m := t*n
  let I := ArrayIndex t A B
  have hb' : 2 ≤ b := by linarith [bits_nonneg (A × B)]
  have ht' : 1 ≤ t := by exact_mod_cast (show (1:ℝ) ≤ t by linarith)
  have he : (m:ℝ)*w^2 = t := by unfold m; rw [Nat.cast_mul,mul_assoc,hn,mul_one]
  obtain ⟨q,e,hi,hd,hq⟩ := binary_index I
  have hq' : (t:ℝ)*bits (A × B) ≤ q+1 := by
    simpa only [I,ArrayIndex,bits_fun,Nat.card_fin] using hq
  let P := mainPart M (target n A B-M) t
  have hp : TP (tile m q w b) (labelled e P) (2*m+b*q+(t:ℝ)/50) := by
    have hc := (horizontal hr hw).mono
      (show 2*n+w*logb 2 (1+(r:ℝ)) ≤ 2*n+1/1000 by linarith)
    have h := retained t hw hw1 hc (middle_error hw hw1 hn hc)
    apply (extend (b := b) e _ h).mono
    unfold m
    rw [Nat.cast_mul]
    linarith [wire_budget (bits_nonneg _) hb hw hw1 hq' ht]
  let E : MatrixTable m I := fun x y => (walsh x y : ℂ) • 1 - P x y
  obtain ⟨J,hJ,hF⟩ := mean_split ht' E (mean_accumulated hm)
  let F := E - J
  have hj := mean_vertical_price ht' he.le hb' hd e J hJ
  let Z := labelled e P + labelled e J
  have hz : TP (tile m q w b) Z (2*m+b*q+(m:ℝ)*w^2/20) := by
    apply (hp.add hj (tile_width hw hw1 hb')).mono
    rw [he,max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) t] :
      2*(m:ℝ)+b*q ≤ 2*m+b*q+(t:ℝ)/50)]
    linarith
  apply unconditional hw hw1 hb' (ht.trans_eq he.symm) hz
  have herr : ideal m q - Z = labelled e F := by
    rw [← energy_on e hi m]
    funext z
    simp only [Z,labelled,Pi.sub_apply,Pi.add_apply]
    split
    · simp [F, E, sub_add_eq_sub_sub]
    · simp
  rw [herr]
  exact energy_bound e hi hd F hF

end Geometry
end
end QuantumCDS
end

open QuantumCDS
open OAI.NumberTheory.Transcendence.Tensor
open Real Matrix QuantumCDS.Geometry Finset
open scoped BigOperators

theorem solution :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n r : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        [Nonempty A] [Nonempty B] (M : Table n A B), HasRank M r →
        mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ δ →
        c * Real.sqrt n ≤ Real.logb 2 (1 + (r : ℝ)) := by
  refine ⟨1/1000,tolerance,by norm_num,tol_pos,?_⟩
  intro n r A B _ _ _ _ _ _ M hr hm
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact logb_nonneg (by norm_num) (by simp)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hs : 1 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hp : 0 < √(n:ℝ) := by linarith
  let w := 1/√(n:ℝ)
  let b := 2+1000*bits (A × B)
  obtain ⟨t,ht⟩ := exists_nat_ge (10000*b)
  by_contra! h
  have hw : w ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have he : (n:ℝ)*w^2 = 1 := by
    rw [show w = 1/√(n:ℝ) from rfl,div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  apply Geometry.mean_contradiction (by unfold w; positivity) hw he le_rfl ht M hr hm
  rw [show w = 1/√(n:ℝ) from rfl,one_div, inv_mul_eq_div]
  exact (div_le_iff₀ hp).mpr h.le
