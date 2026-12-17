-- Prove2me | solution 1 for QuantumCDS.Geometry.unconditional
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:45:29.820252+00:00
-- url     : https://prove2.me/submissions/c4b27ecf-e41c-4742-8008-07c7fb89d680

import Definitions.hex_c8.hex_3b.Def_SqrtCDS_Layouts
import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Definitions.hex_d8.hex_1a.Def_SqrtCDS_Tile
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import Mathlib.Topology.Algebra.MvPolynomial
import Theorems.hex_e5.hex_30.Thm_OAI_NumberTheory_Transcendence_Tensor_BlockObstruction_assembled_sqrtCDS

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

abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)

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

def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0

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

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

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


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Table.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

namespace DivBy

variable {z w : ℂ} {d e : ℤ}

end DivBy

/-- A table of tensors with row exponents (archimedean estimates
for row sums) and column exponents (divisibility in the column). -/
structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ

end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Spec.lean

section

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- Products of wire and triple labels, with positions allowed to coincide.
`IsTarget L Y w` records the layout, tensor and nominal price (bits × length).
Includes the empty product. Use `reindex` to rearrange legs. -/
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w

namespace IsTarget

variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}

theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)

end IsTarget

theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifierSpec.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

@[simp] theorem ind_true : ind True = 1 := by simp [ind]

@[simp] theorem ind_false : ind False = 0 := by simp [ind]

theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]

theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]

theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm

theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm

/-- The geometric input. Output wires fixed as the
amplification ratio tends to infinity. -/
def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)

end Robust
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
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  ext t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  ext s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  ext s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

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

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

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

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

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

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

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

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]

theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)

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

theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f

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

theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩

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

theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])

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


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Routes.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}

variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}

variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}

variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

/-- The indicator has price at most `c`. -/
def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c

namespace Pays

theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h

theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc

theorem congr {Q : X → Prop} (h : Pays L P c) (hQ : ∀ x, P x ↔ Q x) :
    Pays L Q c := by
  simpa only [show P = Q from funext fun x => propext (hQ x)] using h

variable [Finite X]

theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm

theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm

theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k

theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h

theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf

theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp

omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)

theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm

end Pays

namespace CanRoute

theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩

/-- Parallel composition. -/
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)

/-- Local reindexing. On the input side we can have an embedding as long
as it's onto the ideal support. -/
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))

/-- With equivalence on the input side. -/
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ

variable {A : Type} {N : Layout Plane A}

/-- A routing protocol via an additive system of constraints.

Think of `X` as observations of input legs, `Z` the output legs,
`A` all auxiliary legs. On ideal inputs this system must realize
the desired output relation. Further require the homogeneous
problem (ideal input, zero output) to have trivial kernel.
-/
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1

end CanRoute

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

namespace Amplifier

variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}

/-- Parallel repetition of a route. -/
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]

end Amplifier
end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

open scoped Classical BigOperators ComplexConjugate

namespace Robust

section Energy

variable {X : Type} [Fintype X]

theorem energy_nonneg (T : X → ℂ) : 0 ≤ energy T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_neg (T : X → ℂ) : energy (-T) = energy T := by
  simp [energy]

theorem energy_add (T U : X → ℂ) :
    energy (T + U) ≤ 2 * (energy T + energy U) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  linarith only [sq_nonneg (‖T x‖ - ‖U x‖)]

theorem energy_sub (T U : X → ℂ) :
    energy (T - U) ≤ 2 * (energy T + energy U) := by
  simpa only [sub_eq_add_neg, energy_neg] using energy_add T (-U)

theorem energy_pi {I : Type} [Fintype I] [DecidableEq I] (T : I → X → ℂ) :
    energy (tpi T) = ∏ i, energy (T i) := by
  simp only [energy, tpi_apply, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum fun i x => ‖T i x‖ ^ 2).symm

theorem energy_pow (T : X → ℂ) (n : ℕ) :
    energy (tpow T n) = energy T ^ n := by
  simp [tpow, energy_pi]

end Energy

variable {X : Type} [AddCommGroup X]

/-- Index group of exponent two, translations local. -/
structure Binary (L : Layout Plane X) : Prop where
  double (x : X) : x + x = 0
  translate (x : X) : L.Local L (· + x)

namespace Binary

variable {L : Layout Plane X}

theorem map (h : Binary L) (f : Plane → Plane) : Binary (L.map f) where
  double := h.double
  translate x := (h.translate x).map f

theorem array {I : Type} {L : I → Layout Plane X}
    (h : ∀ i, Binary (L i)) : Binary (Layout.pi L) where
  double _ := funext fun i => (h i).double _
  translate x _ _ _ e i := (h i).translate (x i) _ (e i)

theorem rel_add (h : Binary L) {p : Plane} {x y z w}
    (ha : L.rel p x y) (hb : L.rel p z w) :
    L.rel p (x + z) (y + w) := by
  apply L.trans (h.translate z _ ha)
  beta_reduce
  rw [add_comm y z, add_comm y w]
  exact h.translate y _ hb

theorem rel_sum (h : Binary L) {p : Plane} {I : Type}
    {s : Finset I} {f g : I → X} (he : ∀ i, L.rel p (f i) (g i)) :
    L.rel p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.rel_add (he i) ih

/-- Every character splits as a product over sites. -/
theorem pure [Finite X] (h : Binary L) (χ : AddChar X ℂ) :
    L.Pure (χ : X → ℂ) := by
  let sites := L.finite_supp.toFinset
  -- projection onto the coordinate at site q
  choose proj hproj using fun (q : Plane) x =>
    L.glue 0 (fun p => if q = p then x else 0)
  refine ⟨sites, 1, fun q x => χ (proj q x), ?_, ?_⟩
  · intro q x y e
    apply congrArg χ
    refine L.separate fun p => L.trans (hproj q x p)
      (L.trans ?_ (L.symm (hproj q y p)))
    split
    · subst p; exact e
    · rfl
  · intro x
    have esum : ∑ q ∈ sites, proj q x = x := by
      refine L.separate fun p => ?_
      by_cases hp : p ∈ L.supp
      · have hp' : p ∈ sites := by simpa [sites]
        simpa [hp'] using h.rel_sum (s := sites) (fun q => hproj q x p)
      · exact L.rel_of_notMem hp _ _
    rw [one_mul]
    apply (congrArg χ esum.symm).trans
    exact (congrArg χ.toMonoidHom (ofAdd_sum sites (proj · x))).trans (map_prod ..)

end Binary

namespace Twirl

variable (H : AddSubgroup X)

/-- Uniform randomness for twirling. -/
abbrev Seed := H × AddChar (X ⧸ H) ℂ

def phase (s : Seed H) : AddChar X ℂ :=
  s.2.compAddMonoidHom (QuotientAddGroup.mk' H)

/-- Monomial matrix (signed permutation in exponent two) preserving the subgroup indicator. -/
def run (s : Seed H) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun T x := T (x + s.1.val) * phase H s x
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

theorem run_apply (s : Seed H) (T : X → ℂ) (x : X) :
    run H s T x = T (x + s.1.val) * s.2 (x : X ⧸ H) := rfl

theorem run_ind (s : Seed H) :
    run H s (fun x => ind (x ∈ H)) = (fun x => ind (x ∈ H)) := by
  funext x
  rw [run_apply, AddSubgroup.add_mem_cancel_right (H := H) s.1.property]
  by_cases hx : x ∈ H
  · simp [hx, (QuotientAddGroup.eq_zero_iff x).mpr hx]
  · simp [hx]

variable [Fintype X]

theorem tp {L : Layout Plane X} (hb : Binary L)
    (s : Seed H) {p : ℝ} {T : X → ℂ} (h : TP L T p) :
    TP L (run H s T) p :=
  ((h.pull (hb.translate s.1.val)).mul (hb.pure (phase H s)).tp).mono (add_zero p).le

/-- Orthogonality across different support cosets. -/
theorem cross (T : X → ℂ) {x y : X} (h : x - y ∉ H) :
    𝔼 s : Seed H, conj (run H s T y) * run H s T x = 0 := by
  have e (s : Seed H) :
      conj (run H s T y) * run H s T x =
        (conj (T (y + s.1.val)) * T (x + s.1.val)) * s.2 ((x - y : X) : X ⧸ H) := by
    simp [run_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [e, ← Finset.mul_expect, AddChar.expect_apply_eq_ite, QuotientAddGroup.eq_zero_iff]
  simp [h]

/-- On a transversal, mean-square of sum is at most the relative energy.
This estimate prevents dimension-dependent losses during routing. -/
theorem expect_sq_sum_le (T : X → ℂ) (t : Finset X)
    (h : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ H → x = y) :
    𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 ≤ energy T / Fintype.card H := by
  have e :
      𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 =
        𝔼 s : Seed H, ∑ x ∈ t, ‖run H s T x‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_eq_single_of_mem y hy ?_
    exact fun x hx hne => cross H T (hne ∘ h x hx y hy)
  rw [e, ← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, norm_mul, AddChar.norm_apply, mul_one, Fintype.expect_const]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := fun z : H × X => z.2 + z.1.val
  have hf : Set.InjOn f (Finset.univ ×ˢ t : Finset (H × X)) := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    change x + a.val = y + b.val at e
    have hd : x - y = b.val - a.val := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have eq := h x (Finset.mem_product.mp hx).2 y (Finset.mem_product.mp hy).2
      (hd ▸ H.sub_mem b.property a.property)
    subst y
    exact Prod.ext (Subtype.ext (add_left_cancel e)) rfl
  rw [← Finset.sum_product', ← Finset.sum_image (f := fun x => ‖T x‖ ^ 2) hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end Twirl

namespace Table

variable {I J : Type} [Fintype I] [Fintype J]

variable (H : AddSubgroup X)

variable [Fintype X] {T : Table I J X} {L : Layout Plane X}

variable [Nonempty I]

end Table

/-- Pointwise subgroup in a power. -/
def many (H : AddSubgroup X) (U : Type) : AddSubgroup (U → X) where
  carrier := { x | ∀ u, x u ∈ H }
  add_mem' hx hy u := H.add_mem (hx u) (hy u)
  zero_mem' _ := H.zero_mem
  neg_mem' hx u := H.neg_mem (hx u)

def manyEquiv (H : AddSubgroup X) (U : Type) : (many H U) ≃ (U → H) where
  toFun x u := ⟨x.val u, x.property u⟩
  invFun y := ⟨fun u => (y u).val, fun u => (y u).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem many_card (H : AddSubgroup X) (U : Type) [Fintype U] [DecidableEq U] :
    Fintype.card (many H U) = Fintype.card H ^ Fintype.card U := by
  rw [Fintype.card_congr (manyEquiv ..), Fintype.card_fun]

namespace Table

end Table

variable (H : AddSubgroup X)

theorem energy_ind :
    energy (fun x => ind (x ∈ H)) = Fintype.card H := by
  simp only [energy, ind, apply_ite (‖·‖), norm_one, norm_zero, ite_pow, one_pow,
    zero_pow (by decide : 2 ≠ 0)]
  simp
  exact (Fintype.card_subtype _).symm

namespace Table

end Table

omit [Fintype X] in
theorem ind_pow (n : ℕ) {Y : X → ℂ} (h : Y = fun x => ind (x ∈ H)) :
    tpow Y n = fun x => ind (x ∈ many H (Fin n)) := by
  subst Y
  funext x
  exact (ind_forall (fun i => x i ∈ H)).symm

end Robust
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

theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]

theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Labels.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

namespace Label

variable (t : Label)

abbrev Index := t.A × t.A × t.A

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

def tensor : t.Index → ℂ := triple t.A ℂ

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

namespace Book

variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

def cost : ℝ := ∑ i, (b.lab i).cost

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

namespace Representable

end Representable

/-- Support subgroup of a book. -/
def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl

/-- Same syndrome (same coset modulo the support). -/
def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

end Book

abbrev Cell (R : ℕ) := Fin R × Fin R

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x

def v : Plane := t.z - t.y

/-- Lattice offset. -/
def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Placement in a grid. -/
def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

/-- Can extract copies of `W` from an array at placements `f`. -/
def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

/-- Running slices in parallel. -/
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]

/-- What we need of a single grid. -/
def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]

open Filter

theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)

/-- All the output wires. -/
def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))

theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e

theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm

theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh

end Book
end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Grid.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

variable {R : ℕ}

inductive Leg
  | a | b | c

inductive Side
  | h | v | d

abbrev Point := ℕ × ℕ

/-- We draw the grid with vertex coordinates shifted up by one. -/
def shift (p : Point) : Point := (p.1, p.2 + 1)

/-- Corners of an up triangle: SW, SE, NE. -/
def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)

/-- Index of the down triangle meeting a side of an up triangle. -/
def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)

/-- Only include down triangles incident to an up triangle. -/
abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }

def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩

/-- Corners of a down triangle: SW, NW, NE. -/
def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)

/-- First and second endpoint (false and true) of a step on the
up triangle and on the down triangle. -/
def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a

def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a

theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl

def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d

abbrev Line (R : ℕ) := Fin R × Tag

namespace Line

def side (p : Line R) := p.2.side

/-- The length-zero lower diagonal is included. -/
def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val

/-- Coordinate before the shift. -/
def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)

theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega

def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)

def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ

theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl

theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega

/-- Index within a direction. -/
def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val

theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega

end Line

def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val

theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega

variable {A : Type}

def origin [NeZero R] : Cell R := (0, 0)

/-- Assign arbitrary signals to the paths. We can integrate them:
make each the up-minus-down difference across every step. -/
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  -- The horizontal, vertical, and diagonal families contribute
  -- separately, each with a cumulative sum.
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..

/-- Zero differences mean both potentials are constant. -/
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl

abbrev Tri (A : Type) := A × A × A

def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2

def diag (x : A) : Tri A := (x, x, x)

theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl

theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl

def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2

theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)

theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)

theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩

abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A

abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A

abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)

def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)

def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2

variable [AddCommGroup A] [NeZero R]

/-- Matching at a step endpoint. -/
def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))

/-- Protocol constraints. -/
def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  -- local: pinning and matching
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  -- down triangles
  (∀ d, Diagonal (a.1 d)) ∧
  -- connections
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)

namespace Valid

variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}

theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel

theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m

theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j

theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm

theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl

theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]

end Valid
end Grid
end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Final.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

namespace Robust.Label

open Grid

variable (t : Label) {R : ℕ}

theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]

theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity

def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v

def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z

def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)

variable (o : Plane)

theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module

def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)

theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring

def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))

theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module

theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module

def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖

theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))

def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]

theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _

variable (f : Side → Plane)

theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i

theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl

theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]

theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (if_neg hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d

def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)

theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))

/-- Auxiliary triangle budget, including halo. -/
def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd

def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A

theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))

theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)

/-- With endpoints far away in direction ±d, the connectors
save the length traversed along d up to an arbitrarily small
error, uniformly on bounded patches. -/
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]

private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]

def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖

theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring

def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)

theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)

open Filter

theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]

theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

end Robust.Label

open Robust

/-- Amplification with separation in each support coset. -/
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid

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


-- Quantum/Walsh.lean

section

namespace QuantumCDS

noncomputable section

open Finset

open scoped BigOperators

variable {n : ℕ}

lemma walsh_product (x y : Word n) :
    walsh x y = ∏ i, if x i && y i then (-1 : ℝ) else 1 := by
  rw [← prod_filter, prod_const]
  unfold walsh ip
  generalize (univ.filter fun i => x i && y i).card = k
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow]; simp [Nat.even_iff.mp h]
  · rw [h.neg_one_pow]; simp [Nat.odd_iff.mp h]

end
end QuantumCDS
end


-- Quantum/GeometryWalsh.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry

open Finset

open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m q : ℕ}

lemma twice (x : Word m) : x+x = 0 := by
  funext i
  exact Bool.xor_self (x i)

def gate (m q : ℕ) : AddSubgroup (Tile m q) :=
  AddSubgroup.ofSub {x | x.1.1.1 = x.1.2.1 ∧ x.1.1.1 + x.1.1.2 = x.1.2.2 ∧ x.2.1 = x.2.2}
    ⟨0, rfl, zero_add _, rfl⟩ (by
      intro x hx y hy
      exact ⟨congrArg₂ (·-·) hx.1 hy.1, by
        change (x.1.1.1-y.1.1.1) + (x.1.1.2-y.1.1.2) = x.1.2.2-y.1.2.2
        rw [← hx.2.1, ← hy.2.1]
        abel, congrArg₂ (·-·) hx.2.2 hy.2.2⟩)

lemma mem_gate (x : Tile m q) : x ∈ gate m q ↔
    x.1.1.1 = x.1.2.1 ∧ x.1.1.1 + x.1.1.2 = x.1.2.2 ∧ x.2.1 = x.2.2 := Iff.rfl

lemma binary_tile (m q : ℕ) (w b : ℝ) : Binary (tile m q w b) where
  double _ :=
    Prod.ext (Prod.ext (Prod.ext (twice _) (twice _)) (Prod.ext (twice _) (twice _)))
      (Prod.ext (twice _) (twice _))
  translate _ _ _ _ h :=
    ⟨⟨⟨fun e => congrArg₂ (·+·) (h.1.1.1 e) rfl, fun e => congrArg₂ (·+·) (h.1.1.2 e) rfl⟩,
      ⟨fun e => congrArg₂ (·+·) (h.1.2.1 e) rfl, fun e => congrArg₂ (·+·) (h.1.2.2 e) rfl⟩⟩,
      ⟨fun e => congrArg₂ (·+·) (h.2.1 e) rfl, fun e => congrArg₂ (·+·) (h.2.2 e) rfl⟩⟩

private lemma symm_walsh (x y : Word m) : walsh x y = walsh y x := by
  simp [walsh_product, Bool.and_comm]

private lemma add_walsh (x y z : Word m) : walsh (x+y) z = walsh x z * walsh y z := by
  simp only [walsh_product, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change (if (x i ^^ y i) && z i then _ else _) = _
  cases x i <;> cases y i <;> cases z i <;> norm_num

private lemma sum_walsh (x y : Word m) :
    (∑ z, walsh x z * walsh y z) = if x=y then (Fintype.card (Word m):ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    have hs (z) : walsh x z * walsh x z = 1 := by unfold walsh; split <;> norm_num
    simp [hs]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let d : Word m := Pi.single i true
  have hd : walsh x d * walsh y d = -1 := by
    have hx (a : Word m) : walsh a d = if a i then -1 else 1 := by
      rw [walsh_product, prod_eq_single i]
      · simp [d]
      · intro j _ hj
        simp [d, Pi.single_eq_of_ne hj]
      · simp
    rw [hx, hx]
    cases h₁ : x i <;> cases h₂ : y i <;> simp_all
  have hr (z : Word m) : walsh x (z+d) * walsh y (z+d) = -(walsh x z * walsh y z) := by
    rw [symm_walsh x, symm_walsh y, add_walsh, add_walsh, mul_mul_mul_comm,
      symm_walsh d x, symm_walsh d y, hd, symm_walsh z x, symm_walsh z y, mul_neg_one]
  have he := Equiv.sum_comp (Equiv.addRight d) (fun z => walsh x z * walsh y z)
  simp only [Equiv.coe_addRight, hr, sum_neg_distrib] at he
  linarith

private def entry (x y : Word m) : ℂ :=
  ((walsh x y / Real.sqrt (Fintype.card (Word m)) : ℝ) : ℂ)

private lemma inner_entry (x y : Word m) :
    (∑ z, entry x z * entry y z) = if x=y then (1:ℂ) else 0 := by
  simp only [entry, ← Complex.ofReal_mul, ← Complex.ofReal_sum, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), ← sum_div, sum_walsh]
  split <;> simp

private lemma parseval (f : Word m → ℂ) :
    (∑ x, ‖∑ y, entry x y * f y‖^2) = ∑ y, ‖f y‖^2 := by
  have h (x y : Word m) : conj (entry x y) = entry x y := by simp [entry]
  have hs (x y : Word m) : entry x y = entry y x := by simp only [entry, symm_walsh x y]
  have hs' (x y z : Word m) :
      entry x y * conj (f y) * (entry x z * f z) =
        entry y x * entry z x * (conj (f y) * f z) := by
    rw [hs x y, hs x z, mul_mul_mul_comm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    map_sum, map_mul, h]
  simp_rw [sum_mul, mul_sum, hs']
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp [← sum_mul, inner_entry]

def up (T : Tile m q → ℂ) (z : Tile m q) : ℂ :=
  ∑ y, entry z.1.1.2 y * T (((z.1.1.1,y),z.1.2),z.2)

def down (T : Tile m q → ℂ) (z : Tile m q) : ℂ :=
  ∑ y, entry z.1.2.2 y * T ((z.1.1,(z.1.2.1,y)),z.2)

def transform (T : Tile m q → ℂ) := down (up T)

lemma transform_energy (T : Tile m q → ℂ) : energy (transform T) = energy T := by
  have h₁ (R : Tile m q → ℂ) : energy (up R) = energy R := by
    simp only [energy, Fintype.sum_prod_type_right (α₁ := (Word m × Word m) × (Word m × Word m)),
      Fintype.sum_prod_type_right (α₁ := Word m × Word m) (α₂ := Word m × Word m),
      Fintype.sum_prod_type (α₁ := Word m) (α₂ := Word m), up]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => parseval _
  have h₂ (R : Tile m q → ℂ) : energy (down R) = energy R := by
    simp only [energy, Fintype.sum_prod_type_right (α₁ := (Word m × Word m) × (Word m × Word m)),
      Fintype.sum_prod_type (α₁ := Word m × Word m) (α₂ := Word m × Word m),
      Fintype.sum_prod_type (α₁ := Word m) (α₂ := Word m), down]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => parseval _
  rw [transform, h₂, h₁]

lemma transform_sub (T R : Tile m q → ℂ) :
    transform (T-R) = transform T - transform R := by
  funext x
  simp [transform, down, up, mul_sub, sum_sub_distrib]

lemma transform_price {w b a : ℝ} {T : Tile m q → ℂ} (ht : TP (tile m q w b) T a) :
    TP (tile m q w b) (transform T) a := by
  have h₁ (R : Tile m q → ℂ) (h : TP (tile m q w b) R a) : TP (tile m q w b) (up R) a := by
    let D := (tile m q w b).prod (Layout.atom (pt (w/2) (1/2)) (Word m))
    have he : D.At (pt (w/2) (1/2)) (fun z => entry z.1.1.1.2 z.2) :=
      fun x y h => congrArg₂ entry (h.1.1.1.2 rfl) (h.2 rfl)
    have hh := h.pull (M := D) (f := fun z => (((z.1.1.1.1,z.2),z.1.1.2),z.1.2))
      (fun _ _ _ e => ⟨⟨⟨e.1.1.1.1,e.2⟩,e.1.1.2⟩,e.1.2⟩)
    exact (he.tp.mul hh).contract.mono (zero_add a).le
  let D := (tile m q w b).prod (Layout.atom (pt (w/2) (-1/2)) (Word m))
  have he : D.At (pt (w/2) (-1/2)) (fun z => entry z.1.1.2.2 z.2) :=
    fun x y h => congrArg₂ entry (h.1.1.2.2 rfl) (h.2 rfl)
  have hh := (h₁ T ht).pull (M := D) (f := fun z => ((z.1.1.1,(z.1.1.2.1,z.2)),z.1.2))
    (fun _ _ _ e => ⟨⟨e.1.1.1,⟨e.1.1.2.1,e.2⟩⟩,e.1.2⟩)
  exact (he.tp.mul hh).contract.mono (zero_add a).le

lemma target_transform (m q : ℕ) :
    transform (ideal m q) = fun x => ind (x ∈ gate m q) := by
  funext ⟨⟨⟨x,y⟩,⟨z,t⟩⟩,⟨i,j⟩⟩
  have he (v : Word m) : entry y v * (walsh x v : ℂ) = entry (x+y) v := by
    simp [entry, add_walsh]
    ring
  by_cases h : x = z ∧ i = j
  · obtain ⟨rfl,rfl⟩ := h
    simp only [transform, down, up, ideal, true_and, and_true, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, he, inner_entry, mem_gate]
    by_cases hz : t = x+y <;> simp [hz, Ne.symm, ind]
  · have hh (u v : Word m) : ¬ (x=z ∧ u=v ∧ i=j) := fun hi => h ⟨hi.1,hi.2.2⟩
    simp [transform, down, up, ideal, hh, ind, mem_gate]

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometrySwap.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry.Swap

open Finset

open scoped Classical

noncomputable section

abbrev Layers (m q : ℕ) := Fin 3 → Tile m q

variable {m q : ℕ}

def spin (j : Fin 3) (z : Plane) :=
  pt ((if j = 1 then -z 0 else z 0)/3) ((z 1 + (1-j.val : ℝ))/3)

lemma spin_dist (j : Fin 3) (x y : Plane) :
    dist (spin j x) (spin j y) = (3:ℝ)⁻¹ * dist x y := by
  have he (z : Plane) : z = pt (z 0) (z 1) := by ext i; fin_cases i <;> rfl
  have hd : dist x y = Real.sqrt ((x 0-y 0)^2+(x 1-y 1)^2) := by
    conv_lhs => rw [he x, he y]
    exact dist_pt ..
  rw [spin, spin, hd, dist_pt, ← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3⁻¹),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  split <;> ring

def wireLabel (n : ℕ) (u v : Plane) : Label where
  A := Word n
  x := u
  y := v
  z := v

def wires (m q : ℕ) (w b : ℝ) : Book where
  I := Bool ⊕ Fin 3
  lab
    | .inl false => wireLabel m (spin 0 (pt (-w/2) (1/2))) (spin 2 (pt (w/2) (-1/2)))
    | .inl true => wireLabel m (spin 0 (pt (w/2) (1/2))) (spin 2 (pt (-w/2) (-1/2)))
    | .inr j => wireLabel q (spin j (pt 0 (b/2))) (spin j (pt 0 (-b/2)))

def join (x : Layers m q) :=
  (x 0).1.2.swap = (x 1).1.1 ∧ (x 1).1.2.swap = (x 2).1.1

def pack (w b : ℝ) (x : Layers m q) : (wires m q w b).Index
  | .inl false => ((x 0).1.1.1,(x 2).1.2.2,(x 2).1.2.2)
  | .inl true => ((x 0).1.1.2,(x 2).1.2.1,(x 2).1.2.1)
  | .inr j => ((x j).2.1,(x j).2.2,(x j).2.2)

private def step (a b : Word m) (i : Word q) : Tile m q := (((a,b),(a,a+b)),(i,i))

private def program (a b : Word m) (i : Fin 3 → Word q) : Layers m q :=
  ![step a b (i 0), step (a+b) a (i 1), step b (a+b) (i 2)]

private lemma cancel (a b : Word m) : a+b+a = b := by
  rw [add_right_comm, twice, zero_add]

private lemma cancel' (a b : Word m) : b+(a+b) = a := by
  rw [add_left_comm, twice, add_zero]

private lemma program_join (a b : Word m) (i : Fin 3 → Word q) : join (program a b i) :=
  ⟨rfl, Prod.ext (cancel a b) rfl⟩

private lemma program_gate (a b : Word m) (i : Fin 3 → Word q) (j : Fin 3) :
    program a b i j ∈ gate m q := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

private lemma step_unique (x : Tile m q) (hx : x ∈ gate m q) :
    x = step x.1.1.1 x.1.1.2 x.2.1 := by
  rw [mem_gate] at hx
  exact Prod.ext (Prod.ext rfl (Prod.ext hx.1.symm hx.2.1.symm)) (Prod.ext rfl hx.2.2.symm)

private lemma determined (x : Layers m q) (h : join x) (hg : ∀ j, x j ∈ gate m q) :
    x = program (x 0).1.1.1 (x 0).1.1.2 (fun j => (x j).2.1) := by
  have h₁ : (x 1).1.1 = ((x 0).1.1.1 + (x 0).1.1.2, (x 0).1.1.1) :=
    h.1.symm.trans (Prod.ext ((mem_gate _).mp (hg 0)).2.1.symm ((mem_gate _).mp (hg 0)).1.symm)
  have h₂ : (x 2).1.1 = ((x 0).1.1.2, (x 0).1.1.1 + (x 0).1.1.2) := by
    rw [← h.2, step_unique _ (hg 1)]
    simp [step, h₁, cancel]
  funext j
  fin_cases j
  · exact step_unique _ (hg 0)
  · exact (step_unique _ (hg 1)).trans (by rw [h₁]; rfl)
  · exact (step_unique _ (hg 2)).trans (by rw [h₂]; rfl)

private lemma label_good (t : Label) (x : t.Index) :
    t.tensor x ≠ 0 ↔ x.1 = x.2.1 ∧ x.1 = x.2.2 := by simp [Label.tensor, triple]

variable {w b : ℝ}

lemma good (x : Layers m q) (h : join x) (hg : ∀ j, x j ∈ gate m q) :
    (wires m q w b).tensor (pack w b x) ≠ 0 := by
  rw [determined x h hg, Book.tensor_ne_zero]
  intro j
  rw [label_good]
  rcases j with (_|_) | i
  · exact ⟨(cancel' _ _).symm, (cancel' _ _).symm⟩
  · exact ⟨rfl,rfl⟩
  · fin_cases i <;> exact ⟨rfl,rfl⟩

lemma cover (y : (wires m q w b).Index) (hy : (wires m q w b).tensor y ≠ 0) :
    ∃ x : Layers m q, (∀ j, x j ∈ gate m q) ∧ join x ∧ pack w b x = y := by
  let a : Word m := (y (.inl false)).1
  let c : Word m := (y (.inl true)).1
  let v : Fin 3 → Word q := fun i => (y (.inr i)).1
  refine ⟨program a c v, program_gate a c v, program_join .., ?_⟩
  funext i
  have hh := (label_good _ _).mp (((wires m q w b).tensor_ne_zero y).mp hy i)
  rcases i with (_|_) | j
  · exact Prod.ext rfl (Prod.ext ((cancel' a c).trans hh.1) ((cancel' a c).trans hh.2))
  · exact Prod.ext rfl (Prod.ext hh.1 hh.2)
  · fin_cases j <;> exact Prod.ext rfl (Prod.ext hh.1 hh.2)

private lemma join_sub (x y : Layers m q) (hx : join x) (hy : join y) : join (x-y) :=
  ⟨congrArg₂ (·-·) hx.1 hy.1, congrArg₂ (·-·) hx.2 hy.2⟩

lemma similar (x y : Layers m q) (hx : join x) (hy : join y)
    (h : ∀ j, x j - y j ∈ gate m q) :
    (wires m q w b).Similar (pack w b x) (pack w b y) := by
  have he : pack w b x - pack w b y = pack w b (x-y) := by
    funext j
    rcases j with (_|_) | i <;> rfl
  rw [Book.Similar, he, Book.mem_diag]
  exact good _ (join_sub x y hx hy) h

lemma unique (x y : Layers m q) (hx : join x) (hy : join y)
    (h : ∀ j, x j - y j ∈ gate m q) (e : pack w b x = pack w b y) : x = y := by
  have h₁ : (x 0).1.1.1 = (y 0).1.1.1 := congrArg (fun z : Word m × Word m × Word m => z.1) (congrFun e (.inl false))
  have h₂ : (x 0).1.1.2 = (y 0).1.1.2 := congrArg Prod.fst (congrFun e (.inl true))
  have h₃ (j : Fin 3) : (x j).2.1 = (y j).2.1 := congrArg (fun z : Word q × Word q × Word q => z.1) (congrFun e (.inr j))
  apply sub_eq_zero.mp
  rw [determined _ (join_sub x y hx hy) h]
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, h₁,h₂,h₃, sub_self]
  funext i
  fin_cases i <;> simp [program,step]

end
end Swap
end Geometry
end QuantumCDS
end


-- Quantum/GeometryBundle.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry.Swap

open Finset

open scoped Classical

noncomputable section

variable {m q : ℕ} {w b : ℝ}

private lemma wire_cost (n : ℕ) (u v : Plane) :
    (wireLabel n u v).cost = dist u v * (n:ℝ) := by
  simp only [wireLabel, Label.cost, perim3, dist_self, dist_comm v u, bits_word]
  ring

lemma cost (m q : ℕ) (hw : 0 < w) (hw1 : w ≤ 1) (hb : 2 ≤ b) :
    2*m+b*q + 105/1000*((m:ℝ)*w^2) ≤ (wires m q w b).cost := by
  have hd : 1 + 21/400*w^2 ≤ Real.sqrt (1 + w^2/9) := by
    apply Real.le_sqrt_of_sq_le
    have hh := mul_le_mul_of_nonneg_right (pow_le_one₀ hw.le hw1 (n := 2)) (sq_nonneg w)
    nlinarith
  have h₁ : 1 + 21/400*w^2 ≤
      dist (spin 0 (pt (-w/2) (1/2))) (spin 2 (pt (w/2) (-1/2))) := by
    rw [spin, spin, dist_pt]
    apply hd.trans_eq
    congr 1
    norm_num [pt, show (2 : Fin 3) ≠ 1 by decide]
    ring
  have h₂ : 1 + 21/400*w^2 ≤
      dist (spin 0 (pt (w/2) (1/2))) (spin 2 (pt (-w/2) (-1/2))) := by
    rw [spin, spin, dist_pt]
    apply hd.trans_eq
    congr 1
    norm_num [pt, show (2 : Fin 3) ≠ 1 by decide]
    ring
  have hv (j : Fin 3) : dist (spin j (pt 0 (b/2))) (spin j (pt 0 (-b/2))) = b/3 := by
    rw [spin_dist, vertical (by linarith : -b/2 ≤ b/2)]
    ring
  change _ ≤ ∑ j : Bool ⊕ Fin 3, ((wires m q w b).lab j).cost
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [wires, wire_cost, hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h₁ hm, mul_le_mul_of_nonneg_right h₂ hm]

def stacked (m q : ℕ) (w b : ℝ) (g : Plane → Plane) : Layout Plane (Layers m q) :=
  Layout.pi fun j => (tile m q w b).map (g ∘ spin j)

lemma pack_local (g : Plane → Plane) :
    (stacked m q w b g).Local ((wires m q w b).layout.map g) (pack w b) := by
  intro s x y h p hp i
  rcases i with (_ | _) | j
  · exact ⟨fun e => (h 0 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.1.1 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.2 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.2 rfl⟩
  · exact ⟨fun e => (h 0 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.1.2 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.1 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.1 rfl⟩
  · exact ⟨fun e => (h j _ (by rw [Function.comp_apply, ← hp, e]; rfl)).2.1 rfl,
      fun e => (h j _ (by rw [Function.comp_apply, ← hp, e]; rfl)).2.2 rfl,
      fun e => (h j _ (by rw [Function.comp_apply, ← hp, e]; rfl)).2.2 rfl⟩

private lemma join_pair (g : Plane → Plane) (i j : Fin 3)
    (hl : spin i (pt (w/2) (-1/2)) = spin j (pt (-w/2) (1/2)))
    (hr : spin i (pt (-w/2) (-1/2)) = spin j (pt (w/2) (1/2))) :
    Pays (stacked m q w b g) (fun x => (x i).1.2.swap = (x j).1.1) 0 := by
  have ha : Pays (stacked m q w b g) (fun x => (x i).1.2.2 = (x j).1.1.1) 0 := by
    apply Pays.site (g (spin i (pt (w/2) (-1/2))))
    intro x y h
    exact congrArg₂ Eq ((h i _ rfl).1.2.2 rfl) ((h j _ (congrArg g hl.symm)).1.1.1 rfl)
  have hc : Pays (stacked m q w b g) (fun x => (x i).1.2.1 = (x j).1.1.2) 0 := by
    apply Pays.site (g (spin i (pt (-w/2) (-1/2))))
    intro x y h
    exact congrArg₂ Eq ((h i _ rfl).1.2.1 rfl) ((h j _ (congrArg g hr.symm)).1.1.2 rfl)
  exact (ha.both_zero hc).congr fun _ => by rw [Prod.ext_iff]; rfl

lemma join_price (g : Plane → Plane) : Pays (stacked m q w b g) join 0 := by
  refine (join_pair g 0 1 ?_ ?_).both_zero (join_pair g 1 2 ?_ ?_) <;>
    ext i <;> fin_cases i <;> norm_num [spin, pt, show (2 : Fin 3) ≠ 1 by decide] <;> ring

end
end Swap
end Geometry
end QuantumCDS
end


-- Quantum/GeometryBlock.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry

open Finset

open scoped BigOperators Classical

noncomputable section

variable {X I : Type} [Fintype I]

structure Rows (L : Layout Plane X) (Y : X → ℂ) (I : Type) [Fintype I] (c α : ℝ) where
  z : I → X → ℂ
  a : I → ℝ
  price : ∀ i, TP L (z i) (c + α * a i)
  total : ∀ x, (∑ i, z i x) = Y x

namespace Rows

variable {L : Layout Plane X} {Y : X → ℂ} {c α : ℝ}

def power [Finite X] (T : Rows L Y I c α) {U : Type} [Fintype U] [DecidableEq U]
    (f : U → Plane → Plane) {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    Rows (Layout.pi fun u => L.map (f u)) (tpi fun _ : U => Y) (U → I)
      (s * (Fintype.card U * c)) (s * α) where
  z i := tpi fun u => T.z (i u)
  a i := ∑ u, T.a (i u)
  price i := by
    refine (TP.tpi fun u => (T.price (i u)).map (f u) hs (fun x y => (hf u x y).le)).mono ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact le_of_eq (by ring)
  total x := by
    have h := Fintype.prod_sum (fun u i => T.z i (x u))
    simp only [T.total] at h
    exact h.symm

private lemma trim {M : Type} {W : M → ℂ} (Z : I → M → ℂ) (a : I → ℝ)
    (ht : ∀ x, ∑ i, Z i x = W x) (he : ∀ i x, ‖Z i x‖ ≤ (2:ℝ)^(-a i))
    (p : ℕ) {b : ℝ} (hb : (Fintype.card I : ℝ) ≤ (2:ℝ)^b) :
    ∃ S : Finset I, (∀ i ∈ S, a i ≤ p + b) ∧
      ∀ x, ‖W x - ∑ i ∈ S, Z i x‖ ≤ ((2:ℝ)^p)⁻¹ := by
  let S := univ.filter (fun i => a i ≤ p+b)
  refine ⟨S, fun i h => (mem_filter.mp h).2, ?_⟩
  intro x
  rw [← ht, ← sum_compl_add_sum S, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ Sᶜ, ‖Z i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Sᶜ, (2:ℝ)^(-((p:ℝ)+b)) := by
      refine sum_le_sum fun i hi => (he i x).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [S] using hi))
    _ ≤ (2:ℝ)^b * 2^(-((p:ℝ)+b)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans hb) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), show b + -((p:ℝ)+b) = -(p:ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma discount {H : Type} [Fintype H] [Nonempty H] [Nonempty I] {W : Wires Plane}
    {δ η : ℝ} {p : ℕ}
    (T : Rows (Layout.pi fun _ : H => W.layout) (tpi fun _ : H => W.tensor ℂ) I c α)
    (he : ∀ i x, ‖T.z i x‖ ≤ (2:ℝ)^(-T.a i))
    (hc : bits I ≤ η * Fintype.card H) (ha : 0 ≤ α)
    (hb : c + α * (p + η) * Fintype.card H ≤ (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I
    z := T.z
    price := fun i => c + α * T.a i
    tp := T.price
    card_le := (bits_le_iff _ _).mp hc
    expansion := ?_ }⟩
  intro k
  let a := fun f : Fin k → I => ∑ j, T.a (f j)
  let Z := fun (f : Fin k → I) (x : Fin k → H → W.Index) => ∏ j, T.z (f j) (x j)
  have ht (x : Fin k → H → W.Index) :
      ∑ f, Z f x = ∏ j, ∏ h, W.tensor ℂ (x j h) := by
    have h := Fintype.prod_sum (fun j i => T.z i (x j))
    simp only [T.total] at h
    exact h.symm
  have he' (f x) : ‖Z f x‖ ≤ (2:ℝ)^(-a f) := by
    rw [show Z f x = _ from rfl, norm_prod, show a f = _ from rfl, ← sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => he _ _)
  have hc' : (Fintype.card (Fin k → I) : ℝ) ≤ (2:ℝ)^(k * (η * Fintype.card H)) := by
    rw [← bits_le_iff, bits_fun, Nat.card_fin]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  obtain ⟨S, hS, hX⟩ := trim Z a ht he' (p*k*Fintype.card H) hc'
  refine ⟨S, ?_, ?_⟩
  · intro f hf
    have hx := hS f hf
    rw [Nat.cast_mul, Nat.cast_mul] at hx
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx ha)).trans
    linear_combination (k:ℝ) * hb
  · intro x
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, mul_zero, sub_zero]
    exact hX x

end Rows
end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryPush.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry

open Finset

open scoped BigOperators Classical

noncomputable section

private lemma simultaneous {J S : Type} [Fintype J] [Nonempty J] [Fintype S] [Nonempty S]
    (g : J → S → ℂ) (a : J → ℝ)
    (h : ∀ i, (𝔼 s, ‖g i s‖ ^ 2) ≤ ((2:ℝ)^a i)^2) :
    ∃ s, ∀ i, ‖g i s‖ ≤ (2:ℝ)^(a i + bits J) := by
  let v (s : S) (i : J) := ‖g i s‖ ^ 2 / ((2:ℝ)^a i)^2
  have hv : (𝔼 s, ∑ i, v s i) ≤ Fintype.card J := by
    rw [expect_sum_comm]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro i _
    simp only [v, div_eq_mul_inv, ← expect_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (h i)
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty hv
  refine ⟨s, fun i => ?_⟩
  have ht := (single_le_sum (f := v s) (fun _ _ => by unfold v; positivity)
    (mem_univ i)).trans hs
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), rpow_bits]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← div_le_iff₀' (by positivity)]
  exact ht.trans (le_self_pow₀ (by exact_mod_cast Fintype.card_pos (α := J)) (by decide))

namespace Rows

variable {X I Z : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Nonempty I]
  {L : Layout Plane X} {Y : X → ℂ} {c α : ℝ}

omit [Nonempty I] in
lemma power_energy (T : Rows L Y I c α) {H : AddSubgroup X}
    (he : ∀ i, energy (T.z i) ≤ ((2:ℝ)^(-T.a i))^2 * Fintype.card H)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) (i : U → I) :
    energy ((T.power f hs hf).z i) ≤
      ((2:ℝ)^(-(T.power f hs hf).a i))^2 * Fintype.card (many H U) := by
  simp only [power, energy_pi, many_card]
  refine (prod_le_prod (fun _ _ => energy_nonneg _) (fun u _ => he (i u))).trans_eq ?_
  rw [prod_mul_distrib, prod_pow, prod_const, card_univ, Nat.cast_pow, ← sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]

variable [Fintype Z] [Nonempty Z] {M : Layout Plane Z}

lemma route (T : Rows L Y I c α) (H : AddSubgroup X) (hb : Binary L)
    (hy : Y = fun x => ind (x ∈ H))
    (he : ∀ i, energy (T.z i) ≤ ((2:ℝ)^(-T.a i))^2 * Fintype.card H)
    {Q : Z → Prop} {d : ℝ}
    (hk : CanRoute L (· ∈ H) (fun x y => x-y ∈ H) M Q d) :
    ∃ A : Rows M (fun z => ind (Q z)) I (c+d+α * (bits I + bits Z)) α,
      ∀ i z, ‖A.z i z‖ ≤ (2:ℝ)^(-A.a i) := by
  obtain ⟨ok, h⟩ := hk
  let f (i : I) (z : Z) (s : Twirl.Seed H) :=
    ∑ x, Twirl.run H s (T.z i) x * ind (ok (x,z))
  have hf (i : I) (z : Z) : (𝔼 s, ‖f i z s‖^2) ≤ ((2:ℝ)^(-T.a i))^2 := by
    let t := univ.filter (fun x => ok (x,z))
    have ht (s) : f i z s = ∑ x ∈ t, Twirl.run H s (T.z i) x := by
      simp [f, t, ind, sum_filter]
    simp_rw [ht]
    apply (Twirl.expect_sq_sum_le H (T.z i) t ?_).trans
    · exact (div_le_iff₀ (by positivity)).mpr (he i)
    · exact fun _ hx _ hy => h.sep z (mem_filter.mp hx).2 (mem_filter.mp hy).2
  obtain ⟨s, hs⟩ := simultaneous (fun p : I × Z => f p.1 p.2)
    (fun p => -T.a p.1) (fun p => hf p.1 p.2)
  refine ⟨{
    z := fun i z => f i z s
    a := fun i => T.a i - (bits I + bits Z)
    price := ?_
    total := ?_ }, ?_⟩
  · intro i
    have hu := (Twirl.tp H hb s (T.price i)).pull (M.local_snd L)
    have hv := h.tp.pull (M := M.prod L) (f := Prod.swap) (fun _ _ _ hp => ⟨hp.2,hp.1⟩)
    exact (hu.mul hv).contract.mono (by linarith)
  · intro z
    have ht : ∀ x, (∑ i, Twirl.run H s (T.z i) x) = ind (x ∈ H) := by
      intro x
      simp only [Twirl.run_apply, ← sum_mul, T.total, hy]
      exact congrFun (Twirl.run_ind H s) x
    unfold f
    rw [sum_comm]
    simp_rw [← sum_mul, ht, ← ind_and]
    have hu : ∀ x y, x ∈ H ∧ ok (x,z) → y ∈ H ∧ ok (y,z) → x = y :=
      fun x y hx hy => h.sep z hx.2 hy.2 (H.sub_mem hx.1 hy.1)
    rw [← ind_exists hu, ← h.support]
  · intro i z
    simpa only [bits_prod, sub_eq_add_neg, neg_add, neg_neg] using hs (i,z)

end Rows
end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryObstruction.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry

open Finset Filter

open scoped BigOperators Classical

noncomputable section

variable {X : Type} [AddCommGroup X] {L : Layout Plane X}
  {Y : X → ℂ} {H : AddSubgroup X} {w : ℝ}

def Expands (L : Layout Plane X) (Y : X → ℂ) (H : AddSubgroup X) (w : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W : Wires Plane, ∀ N : ℕ, ∃ R : ℕ, N ≤ R ∧
    Nonempty (Amplifier L Y (fun x y => x-y ∈ H) w W ε R)

lemma large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))

private lemma target {W : Wires Plane} (z : W.Index) :
    ind (W.tensor ℂ z ≠ 0) = W.tensor ℂ z := by
  rcases W.isTarget.zero_or_one z with e | e <;> simp [e]

private lemma input (hy : Y = fun x => ind (x ∈ H)) {n : ℕ} (x : Fin n → X) :
    tpow Y n x ≠ 0 ↔ x ∈ many H (Fin n) := by
  rw [ind_pow H n hy]
  simp [ind]

variable [Fintype X]

theorem obstruction [BlockObstruction] (hb : Binary L) (hy : Y = fun x => ind (x ∈ H))
    (h : Expands L Y H w) {δ α : ℝ} (hd : 0 < δ) (ha : 0 ≤ α)
    (ht : ∀ᶠ n : ℕ in atTop, ∃ T : Rows (L.pow n) (tpow Y n) Bool ((w-3*δ)*n) α,
      ∀ i, energy (T.z i) ≤ ((2:ℝ)^(-T.a i))^2 * Fintype.card (many H (Fin n))) : False := by
  obtain ⟨W, hW⟩ := h δ hd
  refine BlockObstruction.forbid W δ hd ?_
  intro p η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and (large (α * (p + 2*η + bits W.Index)) δ hd))
  obtain ⟨R,hr,⟨a⟩⟩ := hW N
  obtain ⟨hR,hp⟩ := hN R hr
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hH : (0:ℝ) < Fintype.card a.H := by positivity
  obtain ⟨n,⟨T,he⟩,hn,hc⟩ := (ht.and ((eventually_gt_atTop (0:ℕ)).and
    (large (bits (a.U → Bool)) (η * Fintype.card a.H) (by positivity)))).exists
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  let K := many (many H (Fin n)) a.U
  let B := T.power a.place (by positivity) a.scale
  have hB : Binary (Layout.pi fun u => (L.pow n).map (a.place u)) :=
    Binary.array fun u => (Binary.array (fun _ : Fin n => hb)).map (a.place u)
  have hy' : (tpi fun _ : a.U => tpow Y n) = fun x => ind (x ∈ K) := by
    funext x
    change (∏ u, tpow Y n (x u)) = ind (∀ u, x u ∈ many H (Fin n))
    rw [ind_forall, ind_pow H n hy]
  have hk := a.pow_route n
  simp_rw [input hy] at hk
  let Q := fun z : Fin n × a.H → W.Index => ∀ j, W.tensor ℂ (z j) ≠ 0
  have hroute := B.route K hB hy' (T.power_energy he a.place (by positivity) a.scale)
    (Q := Q) hk
  have hz : (fun z => ind (Q z)) = (tpi fun _ : Fin n × a.H => W.tensor ℂ) := by
    funext z
    unfold Q
    rw [ind_forall]
    exact prod_congr rfl fun _ _ => target _
  rw [hz] at hroute
  obtain ⟨A,hA⟩ := hroute
  refine A.discount hA ?_ (by positivity) ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hc.trans_eq (by ring)
  · rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, mul_assoc (R:ℝ), inv_mul_cancel_left₀ hR'.ne']
    have hh := (inv_mul_le_iff₀ hR').mpr hp
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n:ℝ) * (Fintype.card a.H : ℝ)) * hh

end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryPower.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry

open Finset Filter

open scoped BigOperators Classical

noncomputable section

namespace Power

variable {X J : Type} [Fintype X]

private lemma energy_close {Y Z : X → ℂ}
    (h : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y) :
    energy Z ≤ 2 * energy Y := by
  have he : energy Z ≤ 3/2 * energy Y + 3 * energy (Y-Z) := by
    simp only [energy, mul_sum, ← sum_add_distrib, Pi.sub_apply]
    apply sum_le_sum
    intro x _
    have ht : ‖Z x‖ ≤ ‖Y x‖ + ‖Y x - Z x‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (Y x) (Y x - Z x)
    nlinarith [sq_nonneg (‖Y x‖ - 2*‖Y x - Z x‖), norm_nonneg (Z x)]
  linarith only [he, h, energy_nonneg Y]

private lemma energy_sum (s : Finset J) (T : J → X → ℂ)
    {v : ℝ} (h : ∀ i ∈ s, energy (T i) ≤ v) :
    energy (fun x => ∑ i ∈ s, T i x) ≤ (s.card : ℝ)^2 * v := by
  calc
    _ ≤ ∑ x, (s.card:ℝ) * ∑ i ∈ s, ‖T i x‖^2 := by
      apply sum_le_sum
      intro x _
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖T i x‖)
    _ = s.card * ∑ i ∈ s, energy (T i) := by rw [← mul_sum, sum_comm]; rfl
    _ ≤ _ := by
      rw [sq, mul_assoc]
      have hh := sum_le_card_nsmul s (fun i => energy (T i)) v h
      rw [nsmul_eq_mul] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)

variable {n : ℕ}

private def mark (i : Bool) : ℝ := if i then 1 else 0

private def count (f : Fin n → Bool) := ∑ j, mark (f j)

private def keep (n : ℕ) := univ.filter (fun f : Fin n → Bool => 19 * count f ≤ n)

private def part (Y Z : X → ℂ) (i : Bool) := if i then Y-Z else Z

private def word (Y Z : X → ℂ) (f : Fin n → Bool) := tpi fun j => part Y Z (f j)

private def first (Y Z : X → ℂ) (n : ℕ) (x : Fin n → X) := ∑ f ∈ keep n, word Y Z f x

omit [Fintype X] in
private lemma residue (Y Z : X → ℂ) (n : ℕ) :
    tpow Y n - first Y Z n = fun x => ∑ f ∈ (keep n)ᶜ, word Y Z f x := by
  funext x
  rw [Pi.sub_apply, sub_eq_iff_eq_add, first, sum_compl_add_sum]
  have h := Fintype.prod_sum (fun j : Fin n => fun i : Bool => part Y Z i (x j))
  simp only [Fintype.sum_bool, part, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply,
    sub_add_cancel] at h
  exact h

private lemma word_energy {Y Z : X → ℂ} (h : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y)
    (f : Fin n → Bool) :
    energy (word Y Z f) ≤ (2:ℝ)^((n:ℝ)-65*count f) * energy (tpow Y n) := by
  have hp (i : Bool) : energy (part Y Z i) ≤ (2:ℝ)^(1-65*mark i) * energy Y := by
    cases i
    · simpa [part, mark] using energy_close h
    · norm_num [part, mark] at h ⊢
      exact h
  have he : ∑ j, (1-65*mark (f j)) = (n:ℝ)-65*count f := by
    simp [count, sum_sub_distrib, ← mul_sum]
  rw [word, energy_pi]
  apply (prod_le_prod (fun _ _ => energy_nonneg _) (fun j _ => hp (f j))).trans_eq
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), he, energy_pow]

private lemma small {Y Z : X → ℂ} (h : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y)
    (n : ℕ) :
    energy (tpow Y n - first Y Z n) ≤ ((2:ℝ)^(-((n:ℝ)/6)))^2 * energy (tpow Y n) := by
  have hh (f : Fin n → Bool) (hf : f ∈ (keep n)ᶜ) :
      energy (word Y Z f) ≤ (2:ℝ)^(-7/3*(n:ℝ)) * energy (tpow Y n) := by
    refine (word_energy h f).trans (mul_le_mul_of_nonneg_right ?_ (energy_nonneg _))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have ht : (n:ℝ) < 19 * count f := by simpa [keep] using hf
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [residue]
  apply (energy_sum _ _ hh).trans
  have hc : ((keep n)ᶜ.card : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    simpa [Fintype.card_fun] using Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (keep n)ᶜ)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
    (by positivity)).trans_eq
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  norm_num
  ring

variable {L : Layout Plane X} {Y Z : X → ℂ} {s b k : ℝ}

private lemma price (hY : TP L Y (b+k)) (hZ : TP L Z (b+k/20))
    (hw : Width L.supp s) (hk : 0 ≤ k) (hs : s ≤ k/1000) (n : ℕ) :
    TP (L.pow n) (first Y Z n) ((b+102/1000*k)*n) := by
  have hp (i : Bool) :
      TP L (part Y Z i) (b+k/20+(19/20*k+s)*mark i) := by
    cases i
    · simpa [part, mark] using hZ
    · simp only [part, mark, ↓reduceIte, mul_one]
      exact (hY.sub hZ hw).mono (by rw [max_eq_left (by linarith : b+k/20 ≤ b+k)]; linarith)
  have ht (f : Fin n → Bool) (hf : f ∈ keep n) :
      TP (L.pow n) (word Y Z f) ((b+101/1000*k)*n) := by
    refine (TP.tpi (fun j => hp (f j))).mono ?_
    have hcnt : 19 * count f ≤ n := (mem_filter.mp hf).2
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    change _ + _ * count f ≤ _
    have hnn : 0 ≤ 19/20*k + s := by linarith [hw.nonneg]
    linarith only [mul_le_mul_of_nonneg_left hcnt hnn,
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n),
      mul_nonneg hk (Nat.cast_nonneg (α := ℝ) n)]
  have hw' : Width (L.pow n).supp s := hw.subset (L.supp_pow n)
  refine (TP.sum_finset hw' ht).mono ?_
  have hcard : Real.logb 2 (keep n).card ≤ n := by
    by_cases h : (keep n).card = 0
    · simp [h]
    have hc : ((keep n).card : ℝ) ≤ (2:ℝ)^n := by
      simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (keep n))
    apply (Real.logb_le_logb_of_le (by norm_num) (by positivity) hc).trans
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith only [mul_le_mul_of_nonneg_left hcard hw.nonneg,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]

theorem no_discount [BlockObstruction] [AddCommGroup X] (H : AddSubgroup X)
    (hb : Binary L) (hy : Y = fun x => ind (x ∈ H)) (hw : Width L.supp s)
    (hY : TP L Y (b+k)) (hZ : TP L Z (b+k/20)) (hk : 0 < k) (hs : s ≤ k/1000)
    (he : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y)
    {w : ℝ} (hp : b+105/1000*k ≤ w) (ha : Expands L Y H w) : False := by
  apply obstruction hb hy ha (δ := k/3000) (α := 10*k) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 10000] with n hn
  have hn' : 10000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnk : 10000*k ≤ (n:ℝ)*k := mul_le_mul_of_nonneg_right hn' hk.le
  let F := first Y Z n
  let G := tpow Y n - F
  have htp : TP (L.pow n) F ((b+102/1000*k)*n) := price hY hZ hw hk.le hs n
  have hey := energy_ind (many H (Fin n))
  rw [← ind_pow H n hy] at hey
  have hnG : energy G ≤ ((2:ℝ)^(-((n:ℝ)/6)))^2 * energy (tpow Y n) := small he n
  refine ⟨{
    z := fun i => if i then G else F
    a := fun i => if i then (n:ℝ)/6 else -1
    price := ?_
    total := ?_ }, ?_⟩
  · intro i
    cases i
    · apply htp.mono
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith only [hnk, hk, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)]
    · refine ((hY.tpow n).sub htp (hw.subset (L.supp_pow n))).mono ?_
      simp only [↓reduceIte]
      rw [max_eq_left (by nlinarith : (b+102/1000*k)*n ≤ (n:ℝ)*(b+k))]
      linarith only [hs, hk, hnk, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)]
  · intro x
    simp [G]
  · intro i
    cases i
    · have hG : energy G ≤ energy (tpow Y n) := by
        refine hnG.trans (mul_le_of_le_one_left (energy_nonneg _) ?_)
        apply pow_le_one₀ (by positivity)
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; positivity)
      have hF := energy_sub (tpow Y n) G
      rw [show tpow Y n - G = F from sub_sub_cancel _ _] at hF
      simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, Real.rpow_one, ← hey]
      linarith
    · exact hnG.trans_eq (by rw [hey]; rfl)

end Power
end
end Geometry
end QuantumCDS
end


-- Quantum/GeometryLift.lean

section

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace QuantumCDS.Geometry.Swap

open Filter

open scoped Classical

noncomputable section

variable {m q R : ℕ} {w b ε : ℝ} {W : Wires Plane}

private def chunk {U : Type} (x : U × Fin 3 → Tile m q) (u : U) : Layers m q :=
  fun i => x (u,i)

private lemma supported (x : Tile m q) : ind (x ∈ gate m q) ≠ 0 ↔ x ∈ gate m q := by
  simp [ind]

private def lift (a : Amplifier (wires m q w b).layout (wires m q w b).tensor
    (wires m q w b).Similar (wires m q w b).cost W ε R) :
    Amplifier (tile m q w b) (fun x => ind (x ∈ gate m q))
      (fun x y => x-y ∈ gate m q) (wires m q w b).cost W ε (3*R) where
  U := a.U × Fin 3
  H := a.H
  card := by rw [Fintype.card_prod, Fintype.card_fin, a.card]; ring
  place j := a.place j.1 ∘ spin j.2
  scale j x y := by
    simp only [Function.comp_apply, a.scale, spin_dist, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    ring
  route := by
    let L := Layout.pi fun j : a.U × Fin 3 => (tile m q w b).map (a.place j.1 ∘ spin j.2)
    let M := Layout.pi fun _ : a.H => W.layout
    let f := fun (x : a.U × Fin 3 → Tile m q) u => pack w b (chunk x u)
    obtain ⟨ok, ho⟩ := a.route
    refine ⟨fun p => (∀ u, join (chunk p.1 u)) ∧ ok (f p.1, p.2), ?_, ?_, ?_⟩
    · have hJ : Pays (L.prod M) (fun p => ∀ u, join (chunk p.1 u)) 0 := by
        apply Pays.all_zero
        intro u
        exact (join_price (a.place u)).pull (L' := L.prod M) (f := fun p => chunk p.1 u)
          (fun _ _ _ hp j => hp.1 (u,j))
      have hF : L.Local (Layout.pi fun u => (wires m q w b).layout.map (a.place u)) f :=
        fun s x y h u => pack_local (a.place u) s (x := chunk x u) (y := chunk y u)
          (fun j => h (u,j))
      have hK := ho.tp.pull (M := L.prod M) (f := fun p => (f p.1,p.2))
        (fun s _ _ hp => ⟨hF s hp.1,hp.2⟩)
      exact ((hJ.tp.mul hK).mono (zero_add _).le).congr fun _ => (ind_and ..).symm
    · intro z
      rw [ho.support]
      constructor
      · rintro ⟨y,hy,hz⟩
        choose x hx hj he using fun u => cover (y u) (hy u)
        let X := fun j : a.U × Fin 3 => x j.1 j.2
        refine ⟨X, fun j => (supported _).mpr (hx j.1 j.2), hj, ?_⟩
        have hxy : f X = y := funext he
        rw [hxy]
        exact hz
      · rintro ⟨x,hx,hj,hz⟩
        exact ⟨f x, fun u => good _ (hj u) (fun j => (supported _).mp (hx (u,j))), hz⟩
    · intro z x y hx hy h
      have hf : f x = f y := ho.sep z hx.2 hy.2 (fun u =>
        similar _ _ (hx.1 u) (hy.1 u) (fun j => h (u,j)))
      funext j
      exact congrFun (unique _ _ (hx.1 j.1) (hy.1 j.1) (fun i => h (j.1,i))
        (congrFun hf j.1)) j.2

lemma expands (m q : ℕ) (w b : ℝ) :
    Expands (tile m q w b) (fun x => ind (x ∈ gate m q)) (gate m q) (wires m q w b).cost := by
  intro ε hε
  obtain ⟨W,hW⟩ := (wires m q w b).amplifies hε
  refine ⟨W, fun N => ?_⟩
  obtain ⟨R,⟨a⟩,hR⟩ := (hW.and (eventually_ge_atTop N)).exists
  exact ⟨3*R, by omega, ⟨lift a⟩⟩

end
end Swap
end Geometry
end QuantumCDS
end


-- Quantum/Geometry.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

theorem impossible [BlockObstruction] : TileObstruction := by
  intro m q w b hw hw1 hb hm Z ht he
  apply Power.no_discount (gate m q) (binary_tile m q w b) (target_transform m q)
    (tile_width hw hw1 hb) (transform_price (ideal_price hb)) (transform_price ht)
    (by linarith) (by linarith) _ (Swap.cost m q hw hw1 hb)
  · rw [target_transform]
    exact Swap.expands m q w b
  · rw [← transform_sub, transform_energy, transform_energy]
    exact he

end Geometry
end QuantumCDS
end

open QuantumCDS
open OAI.NumberTheory.Transcendence.Tensor QuantumCDS.Geometry

theorem solution : TileObstruction :=
  @impossible BlockObstruction.assembled_sqrtCDS
