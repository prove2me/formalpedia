-- Prove2me | solution 1 for MetabelianHyperfinite.metabelianOrbit_hyperfinite
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-11T07:44:15.422883+00:00
-- url     : https://prove2.me/submissions/626b6670-2676-4145-9482-32036bde0288

import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Interval.Finset.Nat
import Definitions.hex_81.hex_fb.Def_HellmanLevy_CBER_IsBorelRel
import Mathlib.Logic.Relation
import Definitions.hex_d4.hex_f8.Def_HellmanLevy_CBER_IsHyperfinite
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Clopen
import Mathlib.Topology.Bases
import Mathlib.Logic.Equiv.List
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Schreier
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

/- Source: Definitions.Def_MetabelianCells -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- A move realized by one of the labels in `C`. -/
def moveRel {G X : Type*} [SMul G X] (C : Set G) (x y : X) : Prop :=
  ∃ g ∈ C, g • x = y

/-- A Borel finite-class equivalence relation on a Borel subset, with each
class contained in an orbit of the ambient action. -/
structure CellFamily (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] where
  support : Set X
  rel : X → X → Prop
  measurable_support : MeasurableSet support
  measurable_rel : MeasurableSet {p : X × X | rel p.1 p.2}
  endpoints_mem : ∀ ⦃x y⦄, rel x y → x ∈ support ∧ y ∈ support
  refl : ∀ ⦃x⦄, x ∈ support → rel x x
  symm : ∀ ⦃x y⦄, rel x y → rel y x
  trans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z
  finite_class : ∀ x, {y | rel x y}.Finite
  within_orbit : ∀ ⦃x y⦄, rel x y → moveRel (Set.univ : Set G) x y

/-- No test pair joins distinct cells of this family. -/
def CellFamily.Separated {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (F : CellFamily G X) (T : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, x ∈ F.support → y ∈ F.support → T x y → F.rel x y

/-- A proper integer-valued group length with at most exponential ball growth. -/
structure ProperIntegerLength (G : Type*) [Group G] where
  len : G → ℕ
  len_one : len 1 = 0
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul : ∀ g h, len (g * h) ≤ len g + len h
  finite_ball : ∀ r : ℕ, {g | len g ≤ r}.Finite
  exponential_ball : ∃ K : ℕ, 1 ≤ K ∧ ∀ r : ℕ, {g | len g ≤ r}.encard ≤ K ^ (r + 1)

/-- The closed ball about the identity. -/
def ProperIntegerLength.ball {G : Type*} [Group G] (L : ProperIntegerLength G)
    (r : ℕ) : Set G :=
  {g | L.len g ≤ r}

/-- The dimension over the rationals of the rationalized abelianization.
For the abelian groups in the cover lemmas this is their rational rank. -/
noncomputable def abelianRank (A : Type*) [Group A] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Abelianization A)))

end MetabelianHyperfinite

end

/- Source: Definitions.Def_MetabelianCovers -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open scoped Pointwise

/-- The finitely generated stages of the abelian quotient, with a positive
integer code and a selected finite generating list for each stage subgroup. -/
structure QuotientStages (G : Type*) [Group G] (A : Subgroup G) [A.Normal] where
  stage : ℕ → Subgroup (G ⧸ A)
  increasing : Monotone stage
  exhaustive : ∀ q, ∃ n, q ∈ stage n
  finitelyGenerated : ∀ n, (stage n).FG
  code : (n : ℕ) → {P : Subgroup (G ⧸ A) // P ≤ stage n} → ℕ
  positiveCode : ∀ n P, 0 < code n P
  injectiveCode : ∀ n, Function.Injective (code n)
  generators : (n : ℕ) → {P : Subgroup (G ⧸ A) // P ≤ stage n} → List (G ⧸ A)
  generate : ∀ n P, Subgroup.closure {q | q ∈ generators n P} = P.val
  generatorsBottom : ∀ n, generators n ⟨⊥, bot_le⟩ = []

variable {G : Type*} [Group G] {A : Subgroup G} [A.Normal]
variable {X : Type*} [MulAction G X]

namespace QuotientStages

/-- The inverse image (G_n) of the quotient stage (Q_n). -/
def ambient (Q : QuotientStages G A) (n : ℕ) : Subgroup G :=
  (Q.stage n).comap (QuotientGroup.mk' A)

/-- The intersection of (Q_n) with the image of the entire point stabilizer. -/
def projectedStabilizer (Q : QuotientStages G A) (n : ℕ) (x : X) :
    {P : Subgroup (G ⧸ A) // P ≤ Q.stage n} :=
  ⟨Q.stage n ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A), inf_le_left⟩

/-- A list of lifts of the selected generators, all fixing the point and
belonging to the given label set and length ball. -/
def HasWitness (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (W : Set G) (x : X) (b : ℕ) : Prop :=
  ∃ w : List G,
    w.map (QuotientGroup.mk' A) = Q.generators n (Q.projectedStabilizer n x) ∧
    ∀ g ∈ w, g ∈ W ∧ g • x = x ∧ L.len g ≤ b

/-- The stabilizer code and the least length bound admitting a witness list. -/
noncomputable def stabilizerHeight (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (x : X) : ℕ :=
  max (Q.code n (Q.projectedStabilizer n x))
    (sInf {b | Q.HasWitness L n Set.univ x b})

/-- The height used at stage (m), the maximum of the stabilizer heights from
levels (1) through (m). -/
noncomputable def height (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (m : ℕ) (x : X) : ℕ :=
  (Finset.Icc 1 m).sup (fun n => Q.stabilizerHeight L n x)

end QuotientStages

/-- A controlled set is contained in the product of a finitely generated
subgroup of the abelian kernel and a finite subset of the ambient stage. -/
def Controlled (A H : Subgroup G) (C : Set G) : Prop :=
  ∃ D : Subgroup G, D ≤ A ∧ D.FG ∧
    ∃ F : Set G, F.Finite ∧ F ⊆ (H : Set G) ∧ C ⊆ (D : Set G) * F

/-- Each pair in the relation has a realizing label in each direction, with
length bounded by the same nondecreasing function of the starting height. -/
def HasBoundedLabels (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (T : X → X → Prop) : Prop :=
  ∃ b : ℕ → ℕ, Monotone b ∧ ∀ ⦃x y⦄, T x y →
    (∃ g ∈ C, g • x = y ∧ L.len g ≤ b (h x)) ∧
    (∃ g ∈ C, g • y = x ∧ L.len g ≤ b (h y))

/-- A test is a reflexive symmetric Borel subrelation of the orbit relation. -/
def IsTest [MeasurableSpace X] (T : X → X → Prop) : Prop :=
  (∀ x, T x x) ∧ Symmetric T ∧ MeasurableSet {p : X × X | T p.1 p.2} ∧
    ∀ ⦃x y⦄, T x y → MulAction.orbitRel G X x y

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoreRelations -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

abbrev BorelRel {X : Type*} [MeasurableSpace X] (R : X → X → Prop) :=
  HellmanLevy.CBER.IsBorelRel R

def RelImage {X : Type*} (R : X → X → Prop) (U : Set X) : Set X :=
  {x | ∃ y ∈ U, R y x}

/-- Composition in the order in which the moves are made. -/
def RelComp {X : Type*} (R S : X → X → Prop) (x z : X) : Prop :=
  ∃ y, R x y ∧ S y z

def RelPow {X : Type*} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0 => Eq
  | n + 1 => RelComp (RelPow R n) R

def restrictRel {X : Type*} (U : Set X) (R : X → X → Prop) (x y : X) : Prop :=
  x ∈ U ∧ y ∈ U ∧ R x y

section Action

variable {G X : Type*} [Group G] [MulAction G X]

theorem orbitRel_iff_move (x y : X) :
    (MulAction.orbitRel G X).r x y ↔ moveRel (Set.univ : Set G) x y := by
  change (∃ g : G, g • y = x) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, mem_univ _, inv_smul_smul g y⟩
  · rintro ⟨g, _, rfl⟩
    exact ⟨g⁻¹, inv_smul_smul g x⟩

theorem moveRel_subset {C D : Set G} (h : C ⊆ D) :
    moveRel (X := X) C ≤ moveRel D := by
  rintro x y ⟨g, hg, rfl⟩
  exact ⟨g, h hg, rfl⟩

theorem RelComp.withinOrbit {R S : X → X → Prop}
    (hR : R ≤ (MulAction.orbitRel G X).r) (hS : S ≤ (MulAction.orbitRel G X).r) :
    RelComp R S ≤ (MulAction.orbitRel G X).r := by
  rintro x z ⟨y, hxy, hyz⟩
  exact (MulAction.orbitRel G X).iseqv.trans (hR x y hxy) (hS y z hyz)

theorem CellFamily.withinOrbit [MeasurableSpace X] (F : CellFamily G X) :
    F.rel ≤ (MulAction.orbitRel G X).r :=
  fun x y h => (orbitRel_iff_move x y).2 (F.within_orbit h)

variable [MeasurableSpace X] [MeasurableConstSMul G X] [Countable G]

theorem measurableSet_relImage {R : X → X → Prop} (hR : BorelRel R)
    (hOrbit : R ≤ (MulAction.orbitRel G X).r) {U : Set X} (hU : MeasurableSet U) :
    MeasurableSet (RelImage R U) := by
  have he : RelImage R U = ⋃ g : G, {x | g • x ∈ U ∧ R (g • x) x} := by
    ext x
    simp only [RelImage, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hRxy⟩
      obtain ⟨g, hg⟩ := hOrbit y x hRxy
      change g • x = y at hg
      exact ⟨g, by simpa only [hg] using hy, by simpa only [hg] using hRxy⟩
    · rintro ⟨g, hg, hrg⟩
      exact ⟨g • x, hg, hrg⟩
  rw [he]
  exact MeasurableSet.iUnion fun g => (hU.preimage (measurable_const_smul g)).inter
    (hR.preimage ((measurable_const_smul g).prodMk measurable_id))

theorem BorelRel.comp {R S : X → X → Prop} (hR : BorelRel R) (hS : BorelRel S)
    (hOrbit : R ≤ (MulAction.orbitRel G X).r) : BorelRel (RelComp R S) := by
  have he : {p : X × X | RelComp R S p.1 p.2} =
      ⋃ g : G, {p : X × X | R p.1 (g • p.1) ∧ S (g • p.1) p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, RelComp]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨g, _, rfl⟩ := (orbitRel_iff_move p.1 y).1 (hOrbit p.1 y hxy)
      exact ⟨g, hxy, hyz⟩
    · rintro ⟨g, hxy, hyz⟩
      exact ⟨g • p.1, hxy, hyz⟩
  change MeasurableSet {p : X × X | RelComp R S p.1 p.2}
  rw [he]
  apply MeasurableSet.iUnion
  intro g
  have hg : Measurable (fun p : X × X => g • p.1) :=
    (measurable_const_smul g).comp measurable_fst
  exact (hR.preimage (measurable_fst.prodMk hg)).inter
    (hS.preimage (hg.prodMk measurable_snd))

variable [MeasurableEq X]

theorem moveRel_measurable (C : Set G) : BorelRel (moveRel (X := X) C) := by
  have he : {p : X × X | moveRel C p.1 p.2} =
      ⋃ g : C, {p : X × X | (g : G) • p.1 = p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, moveRel]
    exact ⟨fun ⟨g, hg, hgp⟩ => ⟨⟨g, hg⟩, hgp⟩, fun ⟨g, hgp⟩ => ⟨g, g.property, hgp⟩⟩
  change MeasurableSet {p : X × X | moveRel C p.1 p.2}
  rw [he]
  exact MeasurableSet.iUnion fun g => measurableSet_eq_fun
    ((measurable_const_smul (g : G)).comp measurable_fst) measurable_snd

theorem orbitRel_borel : BorelRel (MulAction.orbitRel G X).r := by
  have he : (MulAction.orbitRel G X).r = moveRel (Set.univ : Set G) :=
    funext fun x => funext fun y => propext (orbitRel_iff_move x y)
  rw [he]
  exact moveRel_measurable _

theorem RelPow.borel {R : X → X → Prop} (hR : BorelRel R)
    (hOrbit : R ≤ (MulAction.orbitRel G X).r) (n : ℕ) :
    BorelRel (RelPow R n) ∧ RelPow R n ≤ (MulAction.orbitRel G X).r := by
  induction n with
  | zero =>
    exact ⟨measurableSet_eq_fun measurable_fst measurable_snd,
      fun x y h => h ▸ (MulAction.orbitRel G X).iseqv.refl x⟩
  | succ n ih =>
    exact ⟨ih.1.comp hR ih.2, RelComp.withinOrbit ih.2 hOrbit⟩

end Action

section Measurable

variable {X : Type*} [MeasurableSpace X]

theorem BorelRel.restrict {R : X → X → Prop} (hR : BorelRel R)
    {U : Set X} (hU : MeasurableSet U) : BorelRel (restrictRel U R) :=
  (hU.preimage measurable_fst).inter ((hU.preimage measurable_snd).inter hR)

theorem BorelRel.inv {R : X → X → Prop} (hR : BorelRel R) :
    BorelRel (fun x y => R y x) :=
  hR.preimage (measurable_snd.prodMk measurable_fst)

theorem BorelRel.or {R S : X → X → Prop} (hR : BorelRel R) (hS : BorelRel S) :
    BorelRel (fun x y => R x y ∨ S x y) := hR.union hS

theorem BorelRel.and {R S : X → X → Prop} (hR : BorelRel R) (hS : BorelRel S) :
    BorelRel (fun x y => R x y ∧ S x y) := hR.inter hS

theorem BorelRel.iUnion {I : Type*} [Countable I] {R : I → X → X → Prop}
    (hR : ∀ i, BorelRel (R i)) : BorelRel (fun x y => ∃ i, R i x y) := by
  change MeasurableSet {p : X × X | ∃ i, R i p.1 p.2}
  have he : {p : X × X | ∃ i, R i p.1 p.2} = ⋃ i, {p : X × X | R i p.1 p.2} := by
    ext p
    simp
  rw [he]
  exact MeasurableSet.iUnion hR

theorem BorelRel.iInter {I : Type*} [Countable I] {R : I → X → X → Prop}
    (hR : ∀ i, BorelRel (R i)) : BorelRel (fun x y => ∀ i, R i x y) := by
  change MeasurableSet {p : X × X | ∀ i, R i p.1 p.2}
  have he : {p : X × X | ∀ i, R i p.1 p.2} = ⋂ i, {p : X × X | R i p.1 p.2} := by
    ext p
    simp
  rw [he]
  exact MeasurableSet.iInter hR

end Measurable

end MetabelianHyperfinite

end

/- Source: MetabelianProof.Assembly -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

private def flat_MetabelianProof_Assembly_tail (E : ℕ → CellFamily G X) (n : ℕ) (x y : X) : Prop :=
  ∀ k : {k : ℕ // n ≤ k}, (E k.val).rel x y

private theorem flat_MetabelianProof_Assembly_tail_borel (E : ℕ → CellFamily G X) (n : ℕ) : BorelRel (flat_MetabelianProof_Assembly_tail E n) :=
  BorelRel.iInter (fun k : {k : ℕ // n ≤ k} => (E k.val).measurable_rel)

private theorem flat_MetabelianProof_Assembly_tail_mono {E : ℕ → CellFamily G X} {n m : ℕ} {x y : X}
    (hnm : n ≤ m) (h : flat_MetabelianProof_Assembly_tail E n x y) : flat_MetabelianProof_Assembly_tail E m x y :=
  fun k => h ⟨k.val,hnm.trans k.property⟩

/-- Combine the two pointwise exhaustions using the first return to the
support of the primary rows. The bounded enumeration prefix makes each
pulled-back class finite. -/
theorem hyperfinite_of_two_exhaustions (U : Set X) (hU : MeasurableSet U)
    (E F : ℕ → CellFamily G X) (_hE : ∀ n, (E n).support = U)
    (_hF : ∀ n, (F n).support = univ)
    (hEevent : ∀ ⦃x y⦄, x ∈ U → y ∈ U → (MulAction.orbitRel G X).r x y →
      ∃ N, ∀ n ≥ N, (E n).rel x y)
    (hFevent : ∀ ⦃x y⦄, x ∉ U → y ∉ U → (MulAction.orbitRel G X).r x y →
      ∃ N, ∀ n ≥ N, (F n).rel x y) :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let P (i : ℕ) : Set X := {x | e i • x ∈ U ∧ ∀ j < i, e j • x ∉ U}
  let Z : Set X := ⋃ i, P i
  have hFirst {i j : ℕ} {x : X} (hi : x ∈ P i) (hj : x ∈ P j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hj.2 i h hi.1).elim
    · exact h
    · exact (hi.2 j h hj.1).elim
  have hP (i : ℕ) : MeasurableSet (P i) := by
    have heq : P i = (fun x : X => e i • x) ⁻¹' U ∩ ⋂ j : Fin i, (fun x : X => e j.val • x) ⁻¹' Uᶜ := by
      ext x
      simp only [P, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff]
      exact and_congr_right (fun _ => ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j,hj⟩⟩)
    rw [heq]
    exact (hU.preimage (measurable_const_smul _)).inter
      (MeasurableSet.iInter fun j => hU.compl.preimage (measurable_const_smul (e j.val)))
  have hZ : MeasurableSet Z := MeasurableSet.iUnion hP
  have hHit {x : X} : x ∈ Z ↔ ∃ g : G, g • x ∈ U := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨e i,hi.1⟩
    · rintro ⟨g,hg⟩
      obtain ⟨i,rfl⟩ := he g
      have h : ∃ n, e n • x ∈ U := ⟨i,hg⟩
      exact mem_iUnion.mpr ⟨Nat.find h,Nat.find_spec h,fun j hj => Nat.find_min h hj⟩
  have hUZ : U ⊆ Z := fun x hx => hHit.mpr ⟨1, by simpa only [one_smul] using hx⟩
  have hZMove {x y : X} (hxy : (MulAction.orbitRel G X).r x y) (hx : x ∈ Z) : y ∈ Z := by
    obtain ⟨a,ha⟩ := hHit.mp hx
    obtain ⟨g,hg⟩ := hxy
    exact hHit.mpr ⟨a*g,by simpa only [mul_smul,hg] using ha⟩
  let inZ (n : ℕ) (x y : X) : Prop :=
    ∃ i j : Fin (n+1), x ∈ P i.val ∧ y ∈ P j.val ∧ flat_MetabelianProof_Assembly_tail E n (e i.val • x) (e j.val • y)
  let outside (n : ℕ) (x y : X) : Prop := x ∉ Z ∧ y ∉ Z ∧ flat_MetabelianProof_Assembly_tail F n x y
  let R (n : ℕ) (x y : X) : Prop := x = y ∨ inZ n x y ∨ outside n x y
  have hInZ {n : ℕ} {x y : X} (h : inZ n x y) : x ∈ Z ∧ y ∈ Z := by
    obtain ⟨i,j,hi,hj,_⟩ := h
    exact ⟨mem_iUnion.mpr ⟨i.val,hi⟩,mem_iUnion.mpr ⟨j.val,hj⟩⟩
  have hWithin {n : ℕ} {x y : X} (h : inZ n x y) : (MulAction.orbitRel G X).r x y := by
    obtain ⟨i,j,_,_,ht⟩ := h
    obtain ⟨g,hg⟩ := (E n).withinOrbit _ _ (ht ⟨n,le_rfl⟩)
    refine ⟨(e i.val)⁻¹ * (g * e j.val),?_⟩
    simp only [mul_smul,hg,inv_smul_smul]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | h | h)
      · exact Or.inl h.symm
      · obtain ⟨i,j,hi,hj,ht⟩ := h
        exact Or.inr (Or.inl ⟨j,i,hj,hi,fun k => (E k.val).symm (ht k)⟩)
      · exact Or.inr (Or.inr ⟨h.2.1,h.1,fun k => (F k.val).symm (h.2.2 k)⟩)
    · rintro x y z (rfl | hxy | hxy) h' <;> try exact h'
      · rcases h' with rfl | hyz | hyz
        · exact Or.inr (Or.inl hxy)
        · obtain ⟨i,j,hi,hj,ht⟩ := hxy
          obtain ⟨l,k,hl,hk,ht'⟩ := hyz
          obtain rfl : j = l := Fin.ext (hFirst hj hl)
          exact Or.inr (Or.inl ⟨i,k,hi,hk,fun m => (E m.val).trans (ht m) (ht' m)⟩)
        · exact (hyz.1 (hInZ hxy).2).elim
      · rcases h' with rfl | hyz | hyz
        · exact Or.inr (Or.inr hxy)
        · exact (hxy.2.1 (hInZ hyz).1).elim
        · exact Or.inr (Or.inr ⟨hxy.1,hyz.2.1,fun k => (F k.val).trans (hxy.2.2 k) (hyz.2.2 k)⟩)
  · intro n
    apply BorelRel.or (R := Eq) (measurableSet_eq_fun measurable_fst measurable_snd)
    apply BorelRel.or
    · apply BorelRel.iUnion
      intro i
      apply BorelRel.iUnion
      intro j
      exact ((hP (i : Fin (n+1)).val).preimage measurable_fst).inter
        (((hP (j : Fin (n+1)).val).preimage measurable_snd).inter
          ((flat_MetabelianProof_Assembly_tail_borel E n).preimage (((measurable_const_smul (e i.val)).comp measurable_fst).prodMk
            ((measurable_const_smul (e j.val)).comp measurable_snd))))
    · exact (flat_MetabelianProof_Assembly_tail_borel F n).restrict hZ.compl
  · intro n x
    let FiniteClass (i j : Fin (n+1)) : Set X :=
      (fun y => e j.val • y) ⁻¹' {z | (E n).rel (e i.val • x) z}
    have hClass (i j : Fin (n+1)) : (FiniteClass i j).Finite := by
      apply ((E n).finite_class _).preimage
      intro a _ b _ hab
      have h := congrArg (fun z : X => (e j.val)⁻¹ • z) hab
      simpa only [inv_smul_smul] using h
    have hClasses : (⋃ i, ⋃ j, FiniteClass i j).Finite :=
      finite_iUnion fun i => finite_iUnion (hClass i)
    apply (((finite_singleton x).union hClasses).union ((F n).finite_class x)).subset
    rintro y (rfl | h | h)
    · exact Or.inl (Or.inl (mem_singleton _))
    · obtain ⟨i,j,_,_,ht⟩ := h
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,ht ⟨n,le_rfl⟩⟩⟩))
    · exact Or.inr (h.2.2 ⟨n,le_rfl⟩)
  · intro n x y h
    rcases h with h | ⟨i,j,hi,hj,ht⟩ | ⟨hx,hy,ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i.castSucc,j.castSucc,hi,hj,flat_MetabelianProof_Assembly_tail_mono (Nat.le_succ n) ht⟩)
    · exact Or.inr (Or.inr ⟨hx,hy,flat_MetabelianProof_Assembly_tail_mono (Nat.le_succ n) ht⟩)
  · intro x y
    constructor
    · intro hxy
      by_cases hx : x ∈ Z
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp (hZMove hxy hx)
        have hh : (MulAction.orbitRel G X).r (e i • x) (e j • y) := by
          obtain ⟨g,hg⟩ := hxy
          refine ⟨e i * g * (e j)⁻¹,?_⟩
          simp only [mul_smul,inv_smul_smul,hg]
        obtain ⟨N,hN⟩ := hEevent hi.1 hj.1 hh
        let n := max (max i j) N
        exact ⟨n,Or.inr (Or.inl
          ⟨⟨i,(le_max_left i j |>.trans (le_max_left _ N)).trans_lt (Nat.lt_succ_self n)⟩,
           ⟨j,(le_max_right i j |>.trans (le_max_left _ N)).trans_lt (Nat.lt_succ_self n)⟩,
           hi,hj,fun k => hN k.val ((le_max_right _ N).trans k.property)⟩)⟩
      · have hy : y ∉ Z := fun hy => hx (hZMove ((MulAction.orbitRel G X).iseqv.symm hxy) hy)
        obtain ⟨N,hN⟩ := hFevent (fun h => hx (hUZ h)) (fun h => hy (hUZ h)) hxy
        exact ⟨N,Or.inr (Or.inr ⟨hx,hy,fun k => hN k.val k.property⟩)⟩
    · rintro ⟨n,rfl | h | h⟩
      · exact (MulAction.orbitRel G X).iseqv.refl x
      · exact hWithin h
      · exact (F n).withinOrbit _ _ (h.2.2 ⟨n,le_rfl⟩)

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoreLength -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite
open Set

namespace ProperIntegerLength

private abbrev flat_MetabelianProof_CoreLength_Letter := ℕ × Bool

private def flat_MetabelianProof_CoreLength_cost (w : List flat_MetabelianProof_CoreLength_Letter) : ℕ := (w.map fun a => a.1 + 1).sum

private def flat_MetabelianProof_CoreLength_letterValue {G : Type*} [Group G] (e : ℕ → G) (a : flat_MetabelianProof_CoreLength_Letter) : G :=
  if a.2 then (e a.1)⁻¹ else e a.1

private def flat_MetabelianProof_CoreLength_value {G : Type*} [Group G] (e : ℕ → G) (w : List flat_MetabelianProof_CoreLength_Letter) : G :=
  (w.map (flat_MetabelianProof_CoreLength_letterValue e)).prod

private def flat_MetabelianProof_CoreLength_inverseWord (w : List flat_MetabelianProof_CoreLength_Letter) : List flat_MetabelianProof_CoreLength_Letter :=
  (w.map fun a => (a.1, !a.2)).reverse

private theorem flat_MetabelianProof_CoreLength_cost_inverse (w : List flat_MetabelianProof_CoreLength_Letter) : flat_MetabelianProof_CoreLength_cost (flat_MetabelianProof_CoreLength_inverseWord w) = flat_MetabelianProof_CoreLength_cost w := by
  simp [flat_MetabelianProof_CoreLength_cost, flat_MetabelianProof_CoreLength_inverseWord, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]

private theorem flat_MetabelianProof_CoreLength_value_inverse {G : Type*} [Group G] (e : ℕ → G) (w : List flat_MetabelianProof_CoreLength_Letter) :
    flat_MetabelianProof_CoreLength_value e (flat_MetabelianProof_CoreLength_inverseWord w) = (flat_MetabelianProof_CoreLength_value e w)⁻¹ := by
  rw [flat_MetabelianProof_CoreLength_value, flat_MetabelianProof_CoreLength_value, List.prod_inv_reverse]
  simp only [flat_MetabelianProof_CoreLength_inverseWord, List.map_reverse, List.map_map]
  congr 3
  funext a
  cases a with
  | mk n b => cases b <;> simp [flat_MetabelianProof_CoreLength_letterValue]

private def flat_MetabelianProof_CoreLength_encode : List flat_MetabelianProof_CoreLength_Letter → List (Option Bool)
  | [] => []
  | a :: w => List.replicate a.1 none ++ some a.2 :: flat_MetabelianProof_CoreLength_encode w

private def flat_MetabelianProof_CoreLength_decode (run : ℕ) : List (Option Bool) → List flat_MetabelianProof_CoreLength_Letter
  | [] => []
  | none :: digits => flat_MetabelianProof_CoreLength_decode (run+1) digits
  | some b :: digits => (run,b) :: flat_MetabelianProof_CoreLength_decode 0 digits

private theorem flat_MetabelianProof_CoreLength_decode_prefix (i run : ℕ) (b : Bool) (digits : List (Option Bool)) :
    flat_MetabelianProof_CoreLength_decode run (List.replicate i none ++ some b :: digits) =
      (run+i,b) :: flat_MetabelianProof_CoreLength_decode 0 digits := by
  induction i generalizing run with
  | zero => simp [flat_MetabelianProof_CoreLength_decode]
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, flat_MetabelianProof_CoreLength_decode, ih]
    congr 2
    omega

private theorem flat_MetabelianProof_CoreLength_decode_encode (w : List flat_MetabelianProof_CoreLength_Letter) : flat_MetabelianProof_CoreLength_decode 0 (flat_MetabelianProof_CoreLength_encode w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [flat_MetabelianProof_CoreLength_encode, flat_MetabelianProof_CoreLength_decode_prefix, ih]

private theorem flat_MetabelianProof_CoreLength_length_encode (w : List flat_MetabelianProof_CoreLength_Letter) : (flat_MetabelianProof_CoreLength_encode w).length = flat_MetabelianProof_CoreLength_cost w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [flat_MetabelianProof_CoreLength_encode, List.length_append, List.length_replicate, List.length_cons,
      ih, flat_MetabelianProof_CoreLength_cost, List.map_cons, List.sum_cons]
    omega

private theorem flat_MetabelianProof_CoreLength_exists_value {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) :
    ∃ n : ℕ, ∃ w : List flat_MetabelianProof_CoreLength_Letter, flat_MetabelianProof_CoreLength_value e w = g ∧ flat_MetabelianProof_CoreLength_cost w ≤ n := by
  obtain ⟨i, rfl⟩ := he g
  exact ⟨i+1, [(i,false)], by simp [flat_MetabelianProof_CoreLength_value, flat_MetabelianProof_CoreLength_letterValue], by simp [flat_MetabelianProof_CoreLength_cost]⟩

private noncomputable def flat_MetabelianProof_CoreLength_wordLength {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) : ℕ := by
  classical
  exact Nat.find (flat_MetabelianProof_CoreLength_exists_value e he g)

private theorem flat_MetabelianProof_CoreLength_wordLength_le {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) {r : ℕ} :
    flat_MetabelianProof_CoreLength_wordLength e he g ≤ r ↔ ∃ w : List flat_MetabelianProof_CoreLength_Letter, flat_MetabelianProof_CoreLength_value e w = g ∧ flat_MetabelianProof_CoreLength_cost w ≤ r := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, hc⟩ := Nat.find_spec (flat_MetabelianProof_CoreLength_exists_value e he g)
    exact ⟨w, hw, hc.trans h⟩
  · exact Nat.find_min' (flat_MetabelianProof_CoreLength_exists_value e he g)

private theorem flat_MetabelianProof_CoreLength_eq_of_padded_eq {A : Type*} {r : ℕ} {u v : List A}
    (hu : u.length ≤ r) (hv : v.length ≤ r)
    (h : ∀ i : Fin r, u[i.val]? = v[i.val]?) : u = v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < r
  · exact h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (hu.trans (Nat.le_of_not_gt hi)),
      List.getElem?_eq_none (hv.trans (Nat.le_of_not_gt hi))]

/-- Every countable group has a proper integer length with exponential ball
growth. The (i)-th enumerated generator and its inverse have cost (i+1). -/
noncomputable def ofCountable (G : Type*) [Group G] [Countable G] : ProperIntegerLength G := by
  classical
  let e : ℕ → G := Classical.choose (exists_surjective_nat G)
  have he : Function.Surjective e := Classical.choose_spec (exists_surjective_nat G)
  let ℓ := flat_MetabelianProof_CoreLength_wordLength e he
  have hmem (g : G) (r : ℕ) : ℓ g ≤ r ↔ ∃ w : List flat_MetabelianProof_CoreLength_Letter, flat_MetabelianProof_CoreLength_value e w = g ∧ flat_MetabelianProof_CoreLength_cost w ≤ r :=
    flat_MetabelianProof_CoreLength_wordLength_le e he g
  have hcard (r : ℕ) : {g | ℓ g ≤ r}.Finite ∧ {g | ℓ g ≤ r}.encard ≤ (4 : ℕ∞)^r := by
    let Ball := {g : G // ℓ g ≤ r}
    have hw (g : Ball) : ∃ w : List flat_MetabelianProof_CoreLength_Letter, flat_MetabelianProof_CoreLength_value e w = g.val ∧ flat_MetabelianProof_CoreLength_cost w ≤ r :=
      (hmem g.val r).1 g.property
    choose w hwval hwcost using hw
    let f (g : Ball) (i : Fin r) := (flat_MetabelianProof_CoreLength_encode (w g))[i.val]?
    have hf : Function.Injective f := by
      intro a b hab
      have henc := flat_MetabelianProof_CoreLength_eq_of_padded_eq
        ((flat_MetabelianProof_CoreLength_length_encode _).trans_le (hwcost a)) ((flat_MetabelianProof_CoreLength_length_encode _).trans_le (hwcost b))
        (fun i => congrFun hab i)
      have hwords : w a = w b := (flat_MetabelianProof_CoreLength_decode_encode _).symm.trans
        ((congrArg (flat_MetabelianProof_CoreLength_decode 0) henc).trans (flat_MetabelianProof_CoreLength_decode_encode _))
      exact Subtype.ext ((hwval a).symm.trans ((congrArg (flat_MetabelianProof_CoreLength_value e) hwords).trans (hwval b)))
    letI : Finite (↑{g : G | ℓ g ≤ r}) := Finite.of_injective f hf
    refine ⟨Set.toFinite _, ?_⟩
    have hN : Nat.card Ball ≤ Nat.card (Fin r → Option (Option Bool)) := Nat.card_le_card_of_injective f hf
    have hT : Nat.card (Fin r → Option (Option Bool)) = 4^r := by
      rw [Nat.card_eq_fintype_card]
      simp
    rw [hT] at hN
    change ENat.card (↑{g : G | ℓ g ≤ r}) ≤ _
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hN
  refine {
    len := ℓ
    len_one := Nat.eq_zero_of_le_zero ((hmem 1 0).2 ⟨[],rfl,le_rfl⟩)
    len_inv := ?_
    len_mul := ?_
    finite_ball := fun r => (hcard r).1
    exponential_ball := ⟨4, by decide, fun r => ?_⟩ }
  · have inv_le (g : G) : ℓ g⁻¹ ≤ ℓ g := by
      obtain ⟨w, hw, hb⟩ := (hmem g (ℓ g)).1 le_rfl
      exact (hmem g⁻¹ (ℓ g)).2
        ⟨flat_MetabelianProof_CoreLength_inverseWord w, (flat_MetabelianProof_CoreLength_value_inverse e w).trans (congrArg Inv.inv hw), (flat_MetabelianProof_CoreLength_cost_inverse w).trans_le hb⟩
    intro g
    exact le_antisymm (inv_le g) (by simpa only [inv_inv] using inv_le g⁻¹)
  · intro g k
    obtain ⟨u, hu, huc⟩ := (hmem g (ℓ g)).1 le_rfl
    obtain ⟨v, hv, hvc⟩ := (hmem k (ℓ k)).1 le_rfl
    exact (hmem (g*k) (ℓ g + ℓ k)).2
      ⟨u++v, by simpa only [flat_MetabelianProof_CoreLength_value, List.map_append, List.prod_append] using congrArg₂ (· * ·) hu hv,
        by simpa only [flat_MetabelianProof_CoreLength_cost, List.map_append, List.sum_append] using Nat.add_le_add huc hvc⟩
  · exact (hcard r).2.trans (by
      change (4 : ℕ∞)^r ≤ 4^(r+1)
      exact pow_le_pow_right₀ (by decide : (1 : ℕ∞) ≤ 4) (Nat.le_succ _))

end ProperIntegerLength
end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoreLabels -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
  {L : ProperIntegerLength G} {h h' : X → ℕ} {C D : Set G} {R S : X → X → Prop}

/-- The height changes by at most twice the length of the acting element. -/
def HeightRegular (L : ProperIntegerLength G) (h : X → ℕ) : Prop :=
  ∀ (g : G) (x : X), h (g • x) ≤ h x + 2 * L.len g

namespace HasBoundedLabels

theorem mono_labels (hR : HasBoundedLabels L h C R) (hCD : C ⊆ D) :
    HasBoundedLabels L h D R := by
  obtain ⟨b,hb,hR⟩ := hR
  refine ⟨b,hb,fun x y hxy => ?_⟩
  obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hR hxy
  exact ⟨⟨g,hCD hg,he,hℓ⟩,⟨k,hCD hk,he',hℓ'⟩⟩

theorem mono_rel (hR : HasBoundedLabels L h C R) (hSR : S ≤ R) :
    HasBoundedLabels L h C S := by
  obtain ⟨b,hb,hR⟩ := hR
  exact ⟨b,hb,fun x y hxy => hR (hSR x y hxy)⟩

theorem mono_height (hR : HasBoundedLabels L h C R) (hh : h ≤ h') :
    HasBoundedLabels L h' C R := by
  obtain ⟨b,hb,hR⟩ := hR
  refine ⟨b,hb,fun x y hxy => ?_⟩
  obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hR hxy
  exact ⟨⟨g,hg,he,hℓ.trans (hb (hh x))⟩,⟨k,hk,he',hℓ'.trans (hb (hh y))⟩⟩

theorem inv (hR : HasBoundedLabels L h C R) :
    HasBoundedLabels L h C (fun x y => R y x) := by
  obtain ⟨b,hb,hR⟩ := hR
  exact ⟨b,hb,fun _ _ hxy => (hR hxy).symm⟩

theorem union (hR : HasBoundedLabels L h C R) (hS : HasBoundedLabels L h D S) :
    HasBoundedLabels L h (C ∪ D) (fun x y => R x y ∨ S x y) := by
  obtain ⟨b,hb,hR⟩ := hR
  obtain ⟨c,hc,hS⟩ := hS
  refine ⟨fun t => max (b t) (c t),fun s t hst => max_le_max (hb hst) (hc hst),?_⟩
  intro x y hxy
  rcases hxy with hxy | hxy
  · obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hR hxy
    exact ⟨⟨g,Or.inl hg,he,hℓ.trans (le_max_left _ _)⟩,
      ⟨k,Or.inl hk,he',hℓ'.trans (le_max_left _ _)⟩⟩
  · obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hS hxy
    exact ⟨⟨g,Or.inr hg,he,hℓ.trans (le_max_right _ _)⟩,
      ⟨k,Or.inr hk,he',hℓ'.trans (le_max_right _ _)⟩⟩

theorem iUnion_finset {I : Type*} (K : Finset I) (A : I → Set G) (T : I → X → X → Prop)
    (hT : ∀ i ∈ K, HasBoundedLabels L h (A i) (T i)) :
    HasBoundedLabels L h (⋃ i ∈ K, A i) (fun x y => ∃ i ∈ K, T i x y) := by
  classical
  choose b hb using fun i : K => hT i i.property
  let B (t : ℕ) := K.attach.sup (fun i => b i t)
  have hdom (i : K) (t : ℕ) : b i t ≤ B t :=
    Finset.le_sup (s := K.attach) (f := fun j => b j t) (Finset.mem_attach K i)
  refine ⟨B,fun _ _ hst => Finset.sup_mono_fun fun i _ => (hb i).1 hst,?_⟩
  rintro x y ⟨i,hi,hxy⟩
  obtain ⟨⟨g,hg,hgxy,hgℓ⟩,⟨k,hk,hkyx,hkℓ⟩⟩ := (hb ⟨i,hi⟩).2 hxy
  exact ⟨⟨g,mem_iUnion₂.mpr ⟨i,hi,hg⟩,hgxy,hgℓ.trans (hdom ⟨i,hi⟩ _)⟩,
    ⟨k,mem_iUnion₂.mpr ⟨i,hi,hk⟩,hkyx,hkℓ.trans (hdom ⟨i,hi⟩ _)⟩⟩

theorem comp (hR : HasBoundedLabels L h C R) (hS : HasBoundedLabels L h D S)
    (hh : HeightRegular L h) : HasBoundedLabels L h (D * C ∪ C * D) (RelComp R S) := by
  obtain ⟨b,hb,hR⟩ := hR
  obtain ⟨c,hc,hS⟩ := hS
  let B (t : ℕ) := max (c (t + 2 * b t) + b t) (b (t + 2*c t) + c t)
  have hB : Monotone B := by
    intro s t hst
    exact max_le_max
      (Nat.add_le_add (hc (Nat.add_le_add hst (Nat.mul_le_mul_left 2 (hb hst)))) (hb hst))
      (Nat.add_le_add (hb (Nat.add_le_add hst (Nat.mul_le_mul_left 2 (hc hst)))) (hc hst))
  refine ⟨B,hB,?_⟩
  rintro x z ⟨y,hxy,hyz⟩
  obtain ⟨⟨g,hg,hgxy,hgℓ⟩,⟨g',hg',hgyx,hgℓ'⟩⟩ := hR hxy
  obtain ⟨⟨k,hk,hkyz,hkℓ⟩,⟨k',hk',hkzy,hkℓ'⟩⟩ := hS hyz
  have hfy : h y ≤ h x + 2 * b (h x) := by
    rw [← hgxy]
    exact (hh g x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hgℓ) _)
  have hry : h y ≤ h z + 2 * c (h z) := by
    rw [← hkzy]
    exact (hh k' z).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hkℓ') _)
  refine ⟨⟨k*g,Or.inl (Set.mul_mem_mul hk hg),by rw [mul_smul,hgxy,hkyz],?_⟩,
    ⟨g'*k',Or.inr (Set.mul_mem_mul hg' hk'),by rw [mul_smul,hkzy,hgyx],?_⟩⟩
  · exact (L.len_mul k g).trans (((Nat.add_le_add (hkℓ.trans (hc hfy)) hgℓ)).trans
      (le_max_left _ _))
  · exact (L.len_mul g' k').trans (((Nat.add_le_add (hgℓ'.trans (hb hry)) hkℓ')).trans
      (le_max_right _ _))

theorem finite_class (hR : HasBoundedLabels L h C R) (x : X) : {y | R x y}.Finite := by
  obtain ⟨b,_,hR⟩ := hR
  refine ((L.finite_ball (b (h x))).image (fun g => g • x)).subset ?_
  rintro y hy
  obtain ⟨g,_,hg,hℓ⟩ := (hR hy).1
  exact ⟨g,hℓ,hg⟩

theorem withinOrbit (hR : HasBoundedLabels L h C R) : R ≤ (MulAction.orbitRel G X).r := by
  obtain ⟨b,_,hR⟩ := hR
  rintro x y hxy
  obtain ⟨g,_,hg,_⟩ := (hR hxy).1
  exact (orbitRel_iff_move x y).2 ⟨g,mem_univ _,hg⟩

end HasBoundedLabels

theorem boundedLabels_eq (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G) (h₁ : 1 ∈ C) :
    HasBoundedLabels L h C Eq :=
  ⟨fun _ => 0, monotone_const, by
    rintro x y rfl
    exact ⟨⟨1,h₁,one_smul _ _,L.len_one.le⟩,⟨1,h₁,one_smul _ _,L.len_one.le⟩⟩⟩

theorem boundedLabels_moveRel (L : ProperIntegerLength G) (h : X → ℕ) (C : Finset G)
    (hInv : ∀ g ∈ C, g⁻¹ ∈ C) : HasBoundedLabels L h (C : Set G) (moveRel (C : Set G)) := by
  refine ⟨fun _ => C.sup L.len, monotone_const,?_⟩
  rintro x y ⟨g,hg,rfl⟩
  exact ⟨⟨g,hg,rfl,Finset.le_sup (f := L.len) hg⟩,
    ⟨g⁻¹,hInv g hg,inv_smul_smul _ _,Finset.le_sup (f := L.len) (hInv g hg)⟩⟩

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverPullback -/
section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MetabelianHyperfinite

open Set

variable {G X Γ : Type*} [Group G] [MulAction G X]

/-- Labels for testing two selected translates of a pair. -/
def stackedTestLabels (V : Finset Γ) (σ : Γ → G) (S : Set G) : Set G :=
  {g | ∃ v ∈ V, ∃ w ∈ V, ∃ s ∈ S, g = σ v * s * (σ w)⁻¹}

/-- Labels for projecting a cell pair back from two selected translates. -/
def pulledLabels (V : Finset Γ) (σ : Γ → G) (L : Set G) : Set G :=
  {g | ∃ v ∈ V, ∃ w ∈ V, ∃ l ∈ L, g = (σ v)⁻¹ * l * σ w}

theorem stackedTestLabels_subset (V : Finset Γ) (σ : Γ → G) {S : Set G}
    {H : Subgroup G} (hσ : ∀ v ∈ V, σ v ∈ H) (hS : S ⊆ H) :
    stackedTestLabels V σ S ⊆ H := by
  rintro g ⟨v, hv, w, hw, s, hs, rfl⟩
  exact H.mul_mem (H.mul_mem (hσ v hv) (hS hs)) (H.inv_mem (hσ w hw))

theorem pulledLabels_subset (V : Finset Γ) (σ : Γ → G) {L : Set G}
    {H : Subgroup G} (hσ : ∀ v ∈ V, σ v ∈ H) (hL : L ⊆ H) :
    pulledLabels V σ L ⊆ H := by
  rintro g ⟨v, hv, w, hw, l, hl, rfl⟩
  exact H.mul_mem (H.mul_mem (H.inv_mem (hσ v hv)) (hL hl)) (hσ w hw)

theorem stackedTestLabels_one (V : Finset Γ) (σ : Γ → G) {S : Set G}
    (hV : V.Nonempty) (hS : 1 ∈ S) : 1 ∈ stackedTestLabels V σ S := by
  obtain ⟨v, hv⟩ := hV
  exact ⟨v, hv, v, hv, 1, hS, by simp⟩

theorem stackedTestLabels_inv (V : Finset Γ) (σ : Γ → G) {S : Set G}
    (hS : ∀ ⦃s⦄, s ∈ S → s⁻¹ ∈ S) {g : G} (hg : g ∈ stackedTestLabels V σ S) :
    g⁻¹ ∈ stackedTestLabels V σ S := by
  obtain ⟨v, hv, w, hw, s, hs, rfl⟩ := hg
  exact ⟨w, hw, v, hv, s⁻¹, hS hs, by simp [mul_assoc]⟩

theorem stackedTestLabels_finite (V : Finset Γ) (σ : Γ → G) {S : Set G} (hS : S.Finite) :
    (stackedTestLabels V σ S).Finite := by
  have he : stackedTestLabels V σ S =
      ⋃ v : (V : Set Γ), ⋃ w : (V : Set Γ), (fun s => σ v.val * s * (σ w.val)⁻¹) '' S := by
    ext g
    simp only [stackedTestLabels, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v, hv, w, hw, s, hs, rfl⟩
      exact ⟨⟨v, hv⟩, ⟨w, hw⟩, s, hs, rfl⟩
    · rintro ⟨v, w, s, hs, rfl⟩
      exact ⟨v.val, v.property, w.val, w.property, s, hs, rfl⟩
  rw [he]
  exact finite_iUnion fun v => finite_iUnion fun w => hS.image _

theorem pulledLabels_finite (V : Finset Γ) (σ : Γ → G) {L : Set G} (hL : L.Finite) :
    (pulledLabels V σ L).Finite := by
  have he : pulledLabels V σ L =
      ⋃ v : (V : Set Γ), ⋃ w : (V : Set Γ), (fun l => (σ v.val)⁻¹ * l * σ w.val) '' L := by
    ext g
    simp only [pulledLabels, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v, hv, w, hw, l, hl, rfl⟩
      exact ⟨⟨v, hv⟩, ⟨w, hw⟩, l, hl, rfl⟩
    · rintro ⟨v, w, l, hl, rfl⟩
      exact ⟨v.val, v.property, w.val, w.property, l, hl, rfl⟩
  rw [he]
  exact finite_iUnion fun v => finite_iUnion fun w => hL.image _

theorem moveRel_stackedTestLabels (V : Finset Γ) (σ : Γ → G) {S : Set G} {v w : Γ}
    (hv : v ∈ V) (hw : w ∈ V) {x y : X} (h : moveRel S x y) :
    moveRel (stackedTestLabels V σ S) (σ v • x) (σ w • y) := by
  obtain ⟨s, hs, hxy⟩ := h
  exact ⟨σ w * s * (σ v)⁻¹, ⟨w, hw, v, hv, s, hs, rfl⟩,
    by rw [mul_smul, inv_smul_smul, mul_smul, hxy]⟩

theorem moveRel_pulledLabels (V : Finset Γ) (σ : Γ → G) {L : Set G} {v w : Γ}
    (hv : v ∈ V) (hw : w ∈ V) {x y : X} (h : moveRel L (σ v • x) (σ w • y)) :
    moveRel (pulledLabels V σ L) x y := by
  obtain ⟨l, hl, hxy⟩ := h
  exact ⟨(σ w)⁻¹ * l * σ v, ⟨w, hw, v, hv, l, hl, rfl⟩,
    by rw [mul_smul, mul_smul, hxy, inv_smul_smul]⟩

/-- The union of the images of the root domain under all chart slots. -/
def slotImage (U : Set X) (V : Finset Γ) (σ : Γ → G) : Set X :=
  {y | ∃ x ∈ U, ∃ v ∈ V, σ v • x = y}

theorem mem_slotImage {U : Set X} {V : Finset Γ} {σ : Γ → G} {v : Γ}
    (hv : v ∈ V) {x : X} (hx : x ∈ U) : σ v • x ∈ slotImage U V σ :=
  ⟨x, hx, v, hv, rfl⟩

theorem measurableSet_slotImage [MeasurableSpace X] [MeasurableConstSMul G X]
    {U : Set X} (hU : MeasurableSet U) (V : Finset Γ) (σ : Γ → G) :
    MeasurableSet (slotImage U V σ) := by
  have he : slotImage U V σ =
      ⋃ v : (V : Set Γ), (fun y => (σ v.val)⁻¹ • y) ⁻¹' U := by
    ext y
    simp only [slotImage, mem_ofPred_eq, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨x, hx, v, hv, hxy⟩ => ⟨⟨v, hv⟩, by rwa [← hxy, inv_smul_smul]⟩,
      fun ⟨v, hv⟩ => ⟨(σ v.val)⁻¹ • y, hv, v.val, v.property, smul_inv_smul _ _⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun v => hU.preimage (measurable_const_smul (σ v.val)⁻¹)

namespace CellFamily

variable [MeasurableSpace X] [MeasurableConstSMul G X]

/-- Pull back cells through a finite family of translates. The same-family test
identifies the two lifts whenever more than one slot sees a point. -/
def pullbackFinite (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀))) : CellFamily G X where
  support := {x | x ∈ U ∧ ∃ v ∈ V, σ v • x ∈ F.support}
  rel x y := x ∈ U ∧ y ∈ U ∧ ∃ v ∈ V, ∃ w ∈ V, F.rel (σ v • x) (σ w • y)
  measurable_support := by
    have he : {x | x ∈ U ∧ ∃ v ∈ V, σ v • x ∈ F.support} =
        U ∩ ⋃ v : (V : Set Γ), (fun x => σ v.val • x) ⁻¹' F.support := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage]
      exact and_congr_right fun _ => ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, h⟩, fun ⟨v, h⟩ => ⟨v.val, v.property, h⟩⟩
    rw [he]
    exact hU.inter (MeasurableSet.iUnion fun v => F.measurable_support.preimage (measurable_const_smul _))
  measurable_rel := by
    have he : {p : X × X | p.1 ∈ U ∧ p.2 ∈ U ∧ ∃ v ∈ V, ∃ w ∈ V, F.rel (σ v • p.1) (σ w • p.2)} =
        (U ×ˢ U) ∩ ⋃ v : (V : Set Γ), ⋃ w : (V : Set Γ),
          (fun p : X × X => (σ v.val • p.1, σ w.val • p.2)) ⁻¹' {p : X × X | F.rel p.1 p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iUnion, mem_preimage]
      exact ⟨fun ⟨hp, hq, v, hv, w, hw, h⟩ => ⟨⟨hp, hq⟩, ⟨v, hv⟩, ⟨w, hw⟩, h⟩,
        fun ⟨⟨hp, hq⟩, v, w, h⟩ => ⟨hp, hq, v.val, v.property, w.val, w.property, h⟩⟩
    rw [he]
    exact (hU.prod hU).inter (MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun w =>
      F.measurable_rel.preimage (((measurable_const_smul (σ v.val)).comp measurable_fst).prodMk
        ((measurable_const_smul (σ w.val)).comp measurable_snd)))
  endpoints_mem := by
    rintro x y ⟨hx, hy, v, hv, w, hw, h⟩
    exact ⟨⟨hx, v, hv, (F.endpoints_mem h).1⟩, ⟨hy, w, hw, (F.endpoints_mem h).2⟩⟩
  refl := by
    rintro x ⟨hx, v, hv, h⟩
    exact ⟨hx, hx, v, hv, v, hv, F.refl h⟩
  symm := by
    rintro x y ⟨hx, hy, v, hv, w, hw, h⟩
    exact ⟨hy, hx, w, hw, v, hv, F.symm h⟩
  trans := by
    rintro x y z ⟨hx, _, v, hv, w, hw, hab⟩ ⟨_, hz, u, hu, t, ht, hcd⟩
    have hBridge := hSep (F.endpoints_mem hab).2 (F.endpoints_mem hcd).1
      (moveRel_stackedTestLabels V σ hw hu ⟨1, h₁, one_smul G y⟩)
    exact ⟨hx, hz, v, hv, t, ht, F.trans hab (F.trans hBridge hcd)⟩
  finite_class := by
    intro x
    let D (v w : (V : Set Γ)) :=
      (fun y => σ w.val • y) ⁻¹' {z | F.rel (σ v.val • x) z}
    have hD (v w : (V : Set Γ)) : (D v w).Finite :=
      (F.finite_class _).preimage (MulAction.injective (σ w.val)).injOn
    apply (finite_iUnion fun v => finite_iUnion fun w => hD v w).subset
    rintro y ⟨_, _, v, hv, w, hw, h⟩
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩⟩
  within_orbit := by
    rintro x y ⟨_, _, v, hv, w, hw, h⟩
    exact moveRel_subset (subset_univ _) x y
      (moveRel_pulledLabels V σ hv hw (F.within_orbit h))

theorem pullbackFinite_separated (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀))) :
    (pullbackFinite U hU V σ S₀ h₁ F hSep).Separated (moveRel S₀) := by
  rintro x y ⟨hx, v, hv, hX⟩ ⟨hy, w, hw, hY⟩ hxy
  exact ⟨hx, hy, v, hv, w, hw, hSep hX hY (moveRel_stackedTestLabels V σ hv hw hxy)⟩

theorem pullbackFinite_moveRel (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀)))
    {L : Set G} (hF : F.rel ≤ moveRel L) :
    (pullbackFinite U hU V σ S₀ h₁ F hSep).rel ≤ moveRel (pulledLabels V σ L) := by
  rintro x y ⟨_, _, v, hv, w, hw, h⟩
  exact moveRel_pulledLabels V σ hv hw (hF _ _ h)

theorem pullbackFinite_bounded (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀)))
    {L₀ : Set G} (hFinite : L₀.Finite) (hF : F.rel ≤ moveRel L₀)
    (L : ProperIntegerLength G) (h : X → ℕ) :
    HasBoundedLabels L h (pulledLabels V σ L₀) (pullbackFinite U hU V σ S₀ h₁ F hSep).rel := by
  classical
  let P := pullbackFinite U hU V σ S₀ h₁ F hSep
  let D := (pulledLabels_finite V σ hFinite).toFinset
  have hLab : P.rel ≤ moveRel (pulledLabels V σ L₀) := pullbackFinite_moveRel U hU V σ S₀ h₁ F hSep hF
  have hLen {x y : X} (hxy : P.rel x y) :
      ∃ g ∈ pulledLabels V σ L₀, g • x = y ∧ L.len g ≤ D.sup L.len := by
    obtain ⟨g, hg, hxy⟩ := hLab x y hxy
    exact ⟨g, hg, hxy, Finset.le_sup ((pulledLabels_finite V σ hFinite).mem_toFinset.mpr hg)⟩
  exact ⟨fun _ => D.sup L.len, monotone_const, fun _ _ hxy => ⟨hLen hxy, hLen (P.symm hxy)⟩⟩

end CellFamily
end MetabelianHyperfinite

end

/- Source: MetabelianProof.CutNear -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite

open Set

/-- An integer-valued extended orbit metric, encoded by its closed balls.
The maps enumerate possible displacements. Uniform finiteness of each ball
is kept separate from this countable enumeration. -/
structure BorelNear (X : Type*) [MeasurableSpace X] where
  near : ℕ → X → X → Prop
  refl : ∀ r x, near r x x
  symm : ∀ r {x y}, near r x y → near r y x
  mono : ∀ {r s}, r ≤ s → ∀ {x y}, near r x y → near s x y
  triangle : ∀ {r s x y z}, near r x y → near s y z → near (r+s) x z
  zero : ∀ {x y}, near 0 x y → x = y
  borel : ∀ r, MeasurableSet {p : X × X | near r p.1 p.2}
  moves : ℕ → X → X
  measurable_moves : ∀ i, Measurable (moves i)
  moves_cover : ∀ {r x y}, near r x y → ∃ i, moves i x = y
  uniformly_finite : ∀ r, ∃ N : ℕ, ∀ x, ∃ t : Finset X, t.card ≤ N ∧
    ∀ y, near r x y → y ∈ t

namespace BorelNear

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

def bounded (A : Set X) (r : ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y

def ball (x : X) (r : ℕ) : Set X := {y | D.near r x y}

def thicken (A : Set X) (r : ℕ) : Set X :=
  {x | ∃ y ∈ A, D.near r x y}

theorem subset_thicken (A : Set X) (r : ℕ) : A ⊆ D.thicken A r :=
  fun x hx => ⟨x,hx,D.refl r x⟩

theorem thicken_mono_set {A B : Set X} (h : A ⊆ B) (r : ℕ) :
    D.thicken A r ⊆ D.thicken B r :=
  fun _ ⟨y,hy,hxy⟩ => ⟨y,h hy,hxy⟩

theorem thicken_mono_radius (A : Set X) {r s : ℕ} (h : r ≤ s) :
    D.thicken A r ⊆ D.thicken A s :=
  fun _ ⟨y,hy,hxy⟩ => ⟨y,hy,D.mono h hxy⟩

theorem thicken_thicken (A : Set X) (r s : ℕ) :
    D.thicken (D.thicken A r) s ⊆ D.thicken A (s+r) := by
  rintro x ⟨y,⟨z,hz,hyz⟩,hxy⟩
  exact ⟨z,hz,D.triangle hxy hyz⟩

def edge (r : ℕ) (A : Set X) (x y : X) : Prop :=
  x ∈ A ∧ y ∈ A ∧ D.near r x y

/-- Reachability by finitely many radius-r steps internal to A. -/
def comp (r : ℕ) (A : Set X) (x y : X) : Prop :=
  x ∈ A ∧ Relation.ReflTransGen (D.edge r A) x y

theorem comp_start {r : ℕ} {A : Set X} {x y : X} (h : D.comp r A x y) : x ∈ A :=
  h.1

theorem comp_end {r : ℕ} {A : Set X} {x y : X} (h : D.comp r A x y) : y ∈ A := by
  rcases h with ⟨hx,h⟩
  cases h
  · exact hx
  · exact ‹D.edge r A _ _›.2.1

theorem comp_refl {r : ℕ} {A : Set X} {x : X} (h : x ∈ A) : D.comp r A x x :=
  ⟨h,.refl⟩

theorem comp_single {r : ℕ} {A : Set X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) (h : D.near r x y) : D.comp r A x y :=
  ⟨hx,.single ⟨hx,hy,h⟩⟩

theorem comp_trans {r : ℕ} {A : Set X} {x y z : X}
    (h : D.comp r A x y) (h' : D.comp r A y z) : D.comp r A x z :=
  ⟨h.1,h.2.trans h'.2⟩

theorem comp_symm {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) : D.comp r A y x := by
  refine ⟨D.comp_end h,?_⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact .refl
  | tail h e ih => exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,D.symm r e.2.2⟩).trans ih

theorem comp_map {Y : Type*} [MeasurableSpace Y] {B : BorelNear Y}
    {A : Set X} {U : Set Y} {r s : ℕ} (f : X → Y) (hf : MapsTo f A U)
    (hstep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y → B.near s (f x) (f y))
    {x y : X} (h : D.comp r A x y) : B.comp s U (f x) (f y) := by
  refine ⟨hf h.1,?_⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact .refl
  | tail h e ih => exact ih.tail ⟨hf e.1,hf e.2.1,hstep e.1 e.2.1 e.2.2⟩

theorem comp_mono {A B : Set X} {r s : ℕ} (h : A ⊆ B) (hrs : r ≤ s)
    {x y : X} (hp : D.comp r A x y) : D.comp s B x y := by
  apply D.comp_map (id : X → X) h _ hp
  intro u v _ _ huv
  exact D.mono hrs huv

def boundComp (A : Set X) (r b : ℕ) : Prop :=
  ∀ ⦃x y⦄, D.comp r A x y → D.near b x y

theorem boundComp_mono {A B : Set X} {r s b c : ℕ}
    (hAB : A ⊆ B) (hrs : r ≤ s) (hbc : b ≤ c) (h : D.boundComp B s b) :
    D.boundComp A r c := by
  intro x y hxy
  exact D.mono hbc (h (D.comp_mono hAB hrs hxy))

theorem exists_near_of_comp {A : Set X} {r : ℕ} {x y : X} (h : D.comp r A x y) :
    ∃ n, D.near n x y := by
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact ⟨0,D.refl 0 x⟩
  | tail h e ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+r,D.triangle hk e.2.2⟩

theorem ball_finite (r : ℕ) (x : X) : (D.ball x r).Finite := by
  obtain ⟨_,h⟩ := D.uniformly_finite r
  obtain ⟨t,_,ht⟩ := h x
  exact t.finite_toSet.subset (fun y hy => ht y hy)

theorem measurableSet_ball (r : ℕ) (x : X) : MeasurableSet (D.ball x r) :=
  (D.borel r).preimage (measurable_const.prodMk measurable_id)

theorem measurableSet_thicken {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    MeasurableSet (D.thicken A r) := by
  have heq : D.thicken A r = ⋃ i : ℕ,
      {x | D.moves i x ∈ A ∧ D.near r x (D.moves i x)} := by
    ext x
    simp only [thicken,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨i,rfl⟩ := D.moves_cover hxy
      exact ⟨i,hy,hxy⟩
    · rintro ⟨i,hi,hxy⟩
      exact ⟨D.moves i x,hi,hxy⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  exact (hA.preimage (D.measurable_moves i)).inter
    ((D.borel r).preimage (measurable_id.prodMk (D.measurable_moves i)))

private def flat_MetabelianProof_CutNear_traceEnd (D : BorelNear X) : List ℕ → X → X
  | [], x => x
  | i :: w, x => flat_MetabelianProof_CutNear_traceEnd D w (D.moves i x)

private def flat_MetabelianProof_CutNear_traceGood (D : BorelNear X) (r : ℕ) (A : Set X) : List ℕ → X → Prop
  | [], x => x ∈ A
  | i :: w, x => x ∈ A ∧ D.near r x (D.moves i x) ∧ flat_MetabelianProof_CutNear_traceGood D r A w (D.moves i x)

private theorem flat_MetabelianProof_CutNear_measurable_traceEnd (w : List ℕ) : Measurable (D.flat_MetabelianProof_CutNear_traceEnd w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (D.measurable_moves i)

private theorem flat_MetabelianProof_CutNear_measurableSet_traceGood {A : Set X} (hA : MeasurableSet A)
    (r : ℕ) (w : List ℕ) : MeasurableSet {x | D.flat_MetabelianProof_CutNear_traceGood r A w x} := by
  induction w with
  | nil => exact hA
  | cons i w ih =>
    exact hA.inter (((D.borel r).preimage (measurable_id.prodMk (D.measurable_moves i))).inter
      (ih.preimage (D.measurable_moves i)))

private theorem flat_MetabelianProof_CutNear_traceGood_start {r : ℕ} {A : Set X} {w : List ℕ} {x : X}
    (h : D.flat_MetabelianProof_CutNear_traceGood r A w x) : x ∈ A := by
  cases w with
  | nil => exact h
  | cons => exact h.1

private theorem flat_MetabelianProof_CutNear_comp_of_traceGood {r : ℕ} {A : Set X} {w : List ℕ} {x : X}
    (h : D.flat_MetabelianProof_CutNear_traceGood r A w x) : D.comp r A x (D.flat_MetabelianProof_CutNear_traceEnd w x) := by
  induction w generalizing x with
  | nil => exact D.comp_refl h
  | cons i w ih =>
    exact D.comp_trans (D.comp_single h.1 (D.flat_MetabelianProof_CutNear_traceGood_start h.2.2) h.2.1) (ih h.2.2)

private theorem flat_MetabelianProof_CutNear_exists_trace_of_comp {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) :
    ∃ w : List ℕ, D.flat_MetabelianProof_CutNear_traceGood r A w x ∧ D.flat_MetabelianProof_CutNear_traceEnd w x = y := by
  rcases h with ⟨hx,h⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],hx,rfl⟩
  | head e h ih =>
    have hh : _ := e.2.1
    obtain ⟨w,hw,he⟩ := ih hh
    obtain ⟨i,hi⟩ := D.moves_cover e.2.2
    refine ⟨i::w,⟨e.1,?_,?_⟩,?_⟩
    · rw [hi]; exact e.2.2
    · rw [hi]; exact hw
    · simp only [flat_MetabelianProof_CutNear_traceEnd,hi]; exact he

theorem comp_iff_trace {r : ℕ} {A : Set X} {x y : X} :
    D.comp r A x y ↔ ∃ w : List ℕ, D.flat_MetabelianProof_CutNear_traceGood r A w x ∧ D.flat_MetabelianProof_CutNear_traceEnd w x = y := by
  refine ⟨D.flat_MetabelianProof_CutNear_exists_trace_of_comp,?_⟩
  rintro ⟨w,hw,rfl⟩
  exact D.flat_MetabelianProof_CutNear_comp_of_traceGood hw

theorem measurableSet_comp [MeasurableEq X]
    {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    MeasurableSet {p : X×X | D.comp r A p.1 p.2} := by
  have heq : {p : X×X | D.comp r A p.1 p.2} = ⋃ w : List ℕ,
      {p : X×X | D.flat_MetabelianProof_CutNear_traceGood r A w p.1 ∧ D.flat_MetabelianProof_CutNear_traceEnd w p.1 = p.2} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion, D.comp_iff_trace]
  rw [heq]
  exact MeasurableSet.iUnion fun w =>
    ((D.flat_MetabelianProof_CutNear_measurableSet_traceGood hA r w).preimage measurable_fst).inter
      (measurableSet_eq_fun ((D.flat_MetabelianProof_CutNear_measurable_traceEnd w).comp measurable_fst) measurable_snd)

/-- The points whose component inside A meets U. -/
def saturate (r : ℕ) (A U : Set X) : Set X :=
  {x | ∃ y ∈ U, D.comp r A x y}

theorem measurableSet_saturate {A U : Set X} (hA : MeasurableSet A)
    (hU : MeasurableSet U) (r : ℕ) : MeasurableSet (D.saturate r A U) := by
  have heq : D.saturate r A U = ⋃ w : List ℕ,
      {x | D.flat_MetabelianProof_CutNear_traceGood r A w x ∧ D.flat_MetabelianProof_CutNear_traceEnd w x ∈ U} := by
    ext x
    simp only [saturate,mem_setOf_eq,mem_iUnion,D.comp_iff_trace]
    constructor
    · rintro ⟨y,hy,w,hw,rfl⟩; exact ⟨w,hw,hy⟩
    · rintro ⟨w,hw,hy⟩; exact ⟨D.flat_MetabelianProof_CutNear_traceEnd w x,hy,w,hw,rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun w =>
    (D.flat_MetabelianProof_CutNear_measurableSet_traceGood hA r w).inter (hU.preimage (D.flat_MetabelianProof_CutNear_measurable_traceEnd w))

end BorelNear

variable {X : Type*} [MeasurableSpace X]

/-- Finite Borel covers at every radius, with uniformly bounded components.
A measurable coloring is equivalent to such a cover by selecting its first set. -/
def BorelAsdimLE (D : BorelNear X) (b : ℕ) (A : Set X) : Prop :=
  ∀ r : ℕ, ∃ U : Fin (b+1) → Set X, ∃ R : ℕ,
    (∀ i, U i ⊆ A) ∧ (∀ i, MeasurableSet (U i)) ∧
    (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R

def HasCoreExhaustion (D : BorelNear X) : Prop :=
  ∃ b : ℕ, ∃ K : ℕ → Set X, Monotone K ∧ (∀ j, MeasurableSet (K j)) ∧
    (∀ x, ∃ j, x ∈ K j) ∧ ∀ j, BorelAsdimLE D b (K j)

end LocalHirschHyperfinite

end

/- Source: Definitions.Def_MetabelianHorizontal -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- The power tower obtained by starting at one and repeatedly raising two to the previous power. -/
def binaryTower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ binaryTower n

/-- The number of base-two logarithms required to get to a number at most one. -/
noncomputable def logStar (n : ℕ) : ℕ :=
  sInf {t | n ≤ binaryTower t}

/-- The word ball for the generators of `A` of ambient length at most `R`. -/
def horizontalWordBall {G : Type*} [Group G] (A : Subgroup G)
    (L : ProperIntegerLength G) (R M : ℕ) : Set G :=
  {g | ∃ w : List G, w.length ≤ M ∧ (∀ a ∈ w, a ∈ A ∧ a ∈ L.ball R) ∧ w.prod = g}

end MetabelianHyperfinite

end

/- Source: MetabelianProof.PaletteWords -/
section

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite.PaletteWord

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Horizontal letters with a given ambient length bound. -/
def generators (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) : Finset G :=
  ((L.finite_ball R).subset (Set.inter_subset_right (t := L.ball R))
    : ((A : Set G) ∩ L.ball R).Finite).toFinset

@[simp] theorem mem_generators (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) (g : G) :
    g ∈ generators A L R ↔ g ∈ A ∧ L.len g ≤ R := by
  unfold generators
  exact Set.Finite.mem_toFinset _

theorem generators_one (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) :
    1 ∈ generators A L R := by simp [L.len_one]

theorem generators_inv (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ)
    {g : G} (hg : g ∈ generators A L R) : g⁻¹ ∈ generators A L R := by
  obtain ⟨hgA,hgL⟩ := (mem_generators A L R g).mp hg
  simp [hgA,L.len_inv,hgL]

theorem generators_mono (A : Subgroup G) (L : ProperIntegerLength G) {R T : ℕ}
    (hRT : R ≤ T) : generators A L R ⊆ generators A L T := by
  intro g hg
  simp only [mem_generators] at hg ⊢
  exact ⟨hg.1,hg.2.trans hRT⟩

theorem generators_conj (A : Subgroup G) [A.Normal] (L : ProperIntegerLength G)
    (R : ℕ) (s : G) {g : G} (hg : g ∈ generators A L R) :
    s * g * s⁻¹ ∈ generators A L (R + 2 * L.len s) := by
  obtain ⟨hA,hL⟩ := (mem_generators A L R g).mp hg
  refine (mem_generators A L _ _).mpr ⟨Subgroup.Normal.conj_mem inferInstance _ hA s,?_⟩
  have h₁ := L.len_mul s g
  have h₂ := L.len_mul (s * g) s⁻¹
  rw [L.len_inv] at h₂
  omega

theorem generators_card (A : Subgroup G) (L : ProperIntegerLength G) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ R : ℕ, (generators A L R).card ≤ K ^ (R + 1) := by
  obtain ⟨K,hK,h⟩ := L.exponential_ball
  refine ⟨K,hK,fun R => ?_⟩
  have hsub : (generators A L R : Set G) ⊆ {g : G | L.len g ≤ R} :=
    fun g hg => ((mem_generators A L R g).mp hg).2
  have hle := (Set.encard_mono hsub).trans (h R)
  have hcast : ((generators A L R).card : ℕ∞) ≤ (K : ℕ∞) ^ (R + 1) := by simpa using hle
  exact_mod_cast hcast

/-- A list with letters from a finite generating set and bounded length. -/
def IsWord (B : Finset G) (r : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ r ∧ (∀ a ∈ w, a ∈ B) ∧ w.prod = g

/-- Finite ball for products of at most the specified number of letters. -/
def ball (B : Finset G) : ℕ → Finset G
  | 0 => {1}
  | r+1 => by
    classical
    exact insert 1 (B * ball B r)

@[simp] theorem mem_ball (B : Finset G) (r : ℕ) (g : G) :
    g ∈ ball B r ↔ IsWord B r g := by
  classical
  induction r generalizing g with
  | zero =>
    constructor
    · intro hg
      have h : g = 1 := by simpa [ball] using hg
      exact ⟨[],by simp,by simp,h.symm⟩
    · rintro ⟨w,hw,_,rfl⟩
      have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp [hnil,ball]
  | succ r ih =>
    constructor
    · intro hg
      simp only [ball,Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · exact ⟨[],by simp,by simp,rfl⟩
      · obtain ⟨b,hb,d,hd,rfl⟩ := Finset.mem_mul.mp hg
        obtain ⟨w,hw,hB,rfl⟩ := (ih d).mp hd
        exact ⟨b::w, by simpa using Nat.succ_le_succ hw,
          fun z hz => by rcases List.mem_cons.mp hz with rfl|hz; exacts [hb,hB z hz], rfl⟩
    · rintro ⟨w,hw,hB,rfl⟩
      cases w with
      | nil => simp [ball]
      | cons b w =>
        have hw' : w.length ≤ r := Nat.le_of_succ_le_succ hw
        refine Finset.mem_insert_of_mem (Finset.mem_mul.mpr ?_)
        exact ⟨b,hB _ List.mem_cons_self,w.prod,
          (ih _).mpr ⟨w,hw',fun a ha => hB a (List.mem_cons_of_mem b ha),rfl⟩,rfl⟩

theorem word_horizontal (A : Subgroup G) (L : ProperIntegerLength G) (R M : ℕ) (g : G) :
    IsWord (generators A L R) M g ↔ g ∈ horizontalWordBall A L R M := by
  simp only [IsWord,horizontalWordBall,Set.mem_ofPred_eq,mem_generators,ProperIntegerLength.ball]

theorem word_mono {B C : Finset G} {r s : ℕ} {g : G} (hBC : B ⊆ C) (hrs : r ≤ s) :
    IsWord B r g → IsWord C s g :=
  fun ⟨w,hw,hB,he⟩ => ⟨w,hw.trans hrs,fun a ha => hBC (hB a ha),he⟩

theorem word_one (B : Finset G) (r : ℕ) : IsWord B r 1 :=
  ⟨[],Nat.zero_le r,by simp,rfl⟩

theorem word_mul {B : Finset G} {r s : ℕ} {a b : G} :
    IsWord B r a → IsWord B s b → IsWord B (r+s) (a*b) := by
  rintro ⟨u,hu,hB,rfl⟩ ⟨v,hv,hC,rfl⟩
  refine ⟨u++v,by simpa using Nat.add_le_add hu hv,?_,List.prod_append⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hB a ha
  · exact hC a ha

theorem word_inv {B : Finset G} (hB : ∀ ⦃x⦄, x ∈ B → x⁻¹ ∈ B) {n : ℕ} {a : G} :
    IsWord B n a → IsWord B n a⁻¹ := by
  rintro ⟨w,hw,h,rfl⟩
  refine ⟨(w.map Inv.inv).reverse,by simpa using hw,?_,(List.prod_inv_reverse w).symm⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  exact hB (h x hx)

theorem word_map {H : Type*} [Group H] (f : G →* H) {B : Finset G} {C : Finset H}
    (hf : ∀ g ∈ B, f g ∈ C) {n : ℕ} {a : G} :
    IsWord B n a → IsWord C n (f a) := by
  rintro ⟨w,hw,h,rfl⟩
  refine ⟨w.map f,by simpa using hw,?_,(map_list_prod f w).symm⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact hf _ (h _ hx)

theorem word_mem_subgroup {B : Finset G} (A : Subgroup G) (hA : ∀ x ∈ B, x ∈ A)
    {n : ℕ} {a : G} : IsWord B n a → a ∈ A := by
  rintro ⟨w,_,h,rfl⟩
  exact A.list_prod_mem (fun x hx => hA x (h x hx))

theorem word_conj {A : Subgroup G} [A.Normal] (L : ProperIntegerLength G)
    {R T n : ℕ} (s : G) (hRT : R + 2 * L.len s ≤ T) {a : G} :
    IsWord (generators A L R) n a → IsWord (generators A L T) n (s*a*s⁻¹) := by
  let f := (MulAut.conj s).toMonoidHom
  exact word_map f fun g hg => generators_mono A L hRT (generators_conj A L R s hg)

theorem ball_card (B : Finset G) (n : ℕ) : (ball B n).card ≤ (B.card+1)^n := by
  classical
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball,pow_succ]
    have hmul := Finset.card_mul_le (s := B) (t := ball B n)
    have hi := Finset.card_insert_le (a := 1) (s := B * ball B n)
    have hpos : 1 ≤ (B.card+1)^n := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ B.card * (ball B n).card + 1 := hi.trans (Nat.add_le_add_right hmul 1)
      _ ≤ B.card * ((B.card+1)^n) + (B.card+1)^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) hpos
      _ = _ := by ring

end MetabelianHyperfinite.PaletteWord

end

/- Source: MetabelianProof.CutWord -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open LocalHirschHyperfinite PaletteWord

variable {G X : Type*} [Group G] [MulAction G X]

theorem isWord_single {B : Finset G} {g : G} (hg : g ∈ B) : IsWord B 1 g :=
  ⟨[g], by simp, by simpa using hg, by simp⟩

theorem isWord_zero {B : Finset G} {g : G} (h : IsWord B 0 g) : g = 1 := by
  obtain ⟨w, hw, _, rfl⟩ := h
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  simp [hnil]

theorem exists_isWord_iff_mem_closure {B : Finset G}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (g : G) :
    (∃ r, IsWord B r g) ↔ g ∈ Subgroup.closure (B : Set G) := by
  constructor
  · rintro ⟨r, hr⟩
    exact word_mem_subgroup _ (fun _ hg => Subgroup.subset_closure hg) hr
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact ⟨1, isWord_single hg⟩
    | one => exact ⟨0, word_one B 0⟩
    | mul a b ha hb h₁ h₂ =>
      obtain ⟨r, hr⟩ := h₁
      obtain ⟨s, hs⟩ := h₂
      exact ⟨r + s, word_mul hr hs⟩
    | inv a ha h =>
      obtain ⟨r, hr⟩ := h
      exact ⟨r, word_inv hInv hr⟩

variable [Countable G] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- The extended word metric in an arbitrary action, allowing stabilizers. -/
noncomputable def wordNear (B : Finset G) (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) :
    BorelNear X where
  near r x y := moveRel (ball B r : Set G) x y
  refl r x := ⟨1, (mem_ball _ _ _).mpr (word_one B r), one_smul G x⟩
  symm r := by
    rintro x y ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, (mem_ball _ _ _).mpr (word_inv hInv ((mem_ball _ _ _).mp hg)),
      inv_smul_smul g x⟩
  mono hrs := by
    rintro x y ⟨g, hg, rfl⟩
    exact ⟨g, (mem_ball _ _ _).mpr (word_mono (fun _ h => h) hrs
      ((mem_ball _ _ _).mp hg)), rfl⟩
  triangle := by
    rintro r s x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    have hWord := word_mul ((mem_ball _ _ _).mp hh) ((mem_ball _ _ _).mp hg)
    rw [Nat.add_comm] at hWord
    exact ⟨h * g, (mem_ball _ _ _).mpr hWord, mul_smul h g x⟩
  zero := by
    rintro x y ⟨g, hg, rfl⟩
    rw [isWord_zero ((mem_ball _ _ _).mp hg), one_smul]
  borel r := moveRel_measurable _
  moves i x := Classical.choose (exists_surjective_nat G) i • x
  measurable_moves i := measurable_const_smul _
  moves_cover := by
    rintro r x y ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := Classical.choose_spec (exists_surjective_nat G) g
    exact ⟨i, by rw [hi]⟩
  uniformly_finite := by
    classical
    intro r
    refine ⟨(ball B r).card, fun x => ⟨(ball B r).image (· • x), Finset.card_image_le, ?_⟩⟩
    rintro y ⟨g, hg, rfl⟩
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩

@[simp] theorem wordNear_near_iff {B : Finset G} {hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {r : ℕ} {x y : X} :
    (wordNear B hInv).near r x y ↔ ∃ g, IsWord B r g ∧ g • x = y := by
  simp only [wordNear, moveRel, Finset.mem_coe, mem_ball]

theorem wordNear_mono_generators {B C : Finset G} {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C} (hBC : B ⊆ C) {r : ℕ} {x y : X} :
    (wordNear B hB).near r x y → (wordNear C hC).near r x y := by
  simp only [wordNear_near_iff]
  exact fun ⟨g, hg, hxy⟩ => ⟨g, word_mono hBC le_rfl hg, hxy⟩

end MetabelianHyperfinite

end

/- Source: HirschProof.NearGeometry -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear
open Set
variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

theorem mixed_bound_of_thicken {A U : Set X} {r a b : ℕ}
    (hAU : A ⊆ D.thicken U a) (h : D.boundComp U (a+r+a) b) :
    D.boundComp A (r) (a+b+a) := by
  classical
  let f : X → X := fun x => if hx : x ∈ A then Classical.choose (hAU hx) else x
  have hf {x : X} (hx : x ∈ A) : f x ∈ U ∧ D.near a x (f x) := by
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (hAU hx)
  intro x y hxy
  have hx := hf (D.comp_start hxy)
  have hy := hf (D.comp_end hxy)
  have hc : D.comp (a+r+a) U (f x) (f y) := by
    apply D.comp_map f (fun _ hz => (hf hz).1) _ hxy
    intro u v hu hv huv
    exact D.triangle (D.triangle (D.symm a (hf hu).2) huv) (hf hv).2
  exact D.triangle (D.triangle hx.2 (h hc)) (D.symm a hy.2)

theorem boundComp_thicken {U : Set X} {r a b : ℕ}
    (h : D.boundComp U (a+r+a) b) : D.boundComp (D.thicken U a) r (a+b+a) :=
  D.mixed_bound_of_thicken Subset.rfl h

theorem asdim_thicken {U : Set X} {b a : ℕ} (h : BorelAsdimLE D b U) :
    BorelAsdimLE D b (D.thicken U a) := by
  intro r
  obtain ⟨V,R,hV,hVm,hcov,hB⟩ := h (a+r+a)
  refine ⟨fun i => D.thicken (V i) a,a+R+a,
    fun i => D.thicken_mono_set (hV i) a,
    fun i => D.measurableSet_thicken (hVm i) a,?_,fun i => D.boundComp_thicken (hB i)⟩
  rintro x ⟨y,hy,hxy⟩
  obtain ⟨i,hi⟩ := hcov y hy
  exact ⟨i,y,hi,hxy⟩

theorem asdim_restrict {U A : Set X} {b : ℕ} (hU : BorelAsdimLE D b U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) : BorelAsdimLE D b A := by
  intro r
  obtain ⟨V,R,hV,hVm,hcov,hB⟩ := hU r
  refine ⟨fun i => V i ∩ A,R, fun _ => inter_subset_right,
    fun i => (hVm i).inter hA,?_,fun i => D.boundComp_mono inter_subset_left le_rfl le_rfl (hB i)⟩
  intro x hx
  obtain ⟨i,hi⟩ := hcov x (hAU hx)
  exact ⟨i,hi,hx⟩

theorem comp_mono_near (D' : BorelNear X) {A : Set X} {r s : ℕ}
    (ht : ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y → D'.near s x y)
    {x y : X} (h : D.comp r A x y) : D'.comp s A x y := by
  exact D.comp_map id (fun _ ha => ha) ht h

private def flat_HirschProof_NearGeometry_subgraph (r : ℕ) (t : Finset X) : SimpleGraph (↑t : Type _) where
  Adj x y := D.near r x.val y.val ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨D.symm r h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem flat_HirschProof_NearGeometry_walk_near {r : ℕ} {t : Finset X} {u v : (↑t : Type _)}
    (p : (D.flat_HirschProof_NearGeometry_subgraph r t).Walk u v) : D.near (r*p.length) u.val v.val := by
  induction p with
  | nil => exact D.refl _ _
  | cons hu p ih =>
    simpa [SimpleGraph.Walk.length_cons,Nat.mul_add,Nat.add_comm] using D.triangle hu.1 ih

theorem near_mul_card_of_comp {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) (t : Finset X) (ht : ∀ z, D.comp r A x z → z ∈ t) :
    D.near (r*t.card) x y := by
  classical
  have hx := h.1
  have hxt := ht x (D.comp_refl hx)
  let u : (↑t : Type _) := ⟨x,hxt⟩
  have hw {z : X} (hz : Relation.ReflTransGen (D.edge r A) x z) :
      Nonempty ((D.flat_HirschProof_NearGeometry_subgraph r t).Walk u ⟨z,ht z ⟨hx,hz⟩⟩) := by
    induction hz with
    | refl => exact ⟨.nil⟩
    | @tail b c hb hbc ih =>
      by_cases he : b = c
      · subst c; exact ih
      · obtain ⟨p⟩ := ih
        exact ⟨p.concat ⟨hbc.2.2,fun hbc' => he (congrArg Subtype.val hbc')⟩⟩
  obtain ⟨p⟩ := hw h.2
  have hlen : p.bypass.length ≤ t.card := by
    have hlt := p.bypass_isPath.length_lt
    simpa using hlt.le
  exact D.mono (Nat.mul_le_mul_left r hlen) (D.flat_HirschProof_NearGeometry_walk_near p.bypass)

/-- A uniform cardinality bound on the components converts to a diameter bound. -/
theorem boundComp_of_small {A : Set X} {r N : ℕ}
    (h : ∀ x, ∃ t : Finset X, t.card ≤ N ∧ ∀ y, D.comp r A x y → y ∈ t) :
    D.boundComp A r (r*N) := by
  intro x y hxy
  obtain ⟨t,ht,hxt⟩ := h x
  exact D.mono (Nat.mul_le_mul_left r ht) (D.near_mul_card_of_comp hxy t hxt)

theorem boundComp_of_comparison (D' : BorelNear X) {A : Set X} {r s R : ℕ}
    (hstep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y → D'.near s x y)
    (h : D'.boundComp A s R) : ∃ L, D.boundComp A r L := by
  obtain ⟨N,hN⟩ := D'.uniformly_finite R
  refine ⟨r*N,D.boundComp_of_small (fun x => ?_)⟩
  obtain ⟨t,ht,hxt⟩ := hN x
  exact ⟨t,ht,fun _ hxy => hxt _ (h (D.comp_mono_near D' hstep hxy))⟩

end LocalHirschHyperfinite.BorelNear

end

/- Source: HirschProof.FiniteComponentColoring -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The ordinary counterpart of the Borel finite cover definition. -/
def OrdinaryAsdimLE (D : BorelNear X) (d : ℕ) (A : Set X) : Prop :=
  ∀ r : ℕ, ∃ U : Fin (d+1) → Set X, ∃ R : ℕ,
    (∀ i, U i ⊆ A) ∧ (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R

namespace BorelNear
variable (D : BorelNear X)

section Parametric
variable {P : Type*} [MeasurableSpace P] [MeasurableEq P]

/-- Add an inert standard Borel parameter to a countably charted metric. -/
def parameterNear (P : Type*) [MeasurableSpace P] [MeasurableEq P] : BorelNear (P×X) where
  near := fun r u v => u.1 = v.1 ∧ D.near r u.2 v.2
  refl := fun r x => ⟨rfl,D.refl r x.2⟩
  symm := by
    intro r x y h
    exact ⟨h.1.symm,D.symm r h.2⟩
  mono := by
    intro r s hrs x y h
    exact ⟨h.1,D.mono hrs h.2⟩
  triangle := by
    intro r s x y z h k
    exact ⟨h.1.trans k.1,D.triangle h.2 k.2⟩
  zero := fun h => Prod.ext h.1 (D.zero h.2)
  borel := fun r =>
    (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
      ((D.borel r).preimage (measurable_fst.snd.prodMk measurable_snd.snd))
  moves := fun n x => (x.1,D.moves n x.2)
  measurable_moves := fun n => measurable_fst.prodMk ((D.measurable_moves n).comp measurable_snd)
  moves_cover := by
    intro r x y h
    obtain ⟨n,hn⟩ := D.moves_cover h.2
    exact ⟨n,Prod.ext h.1 hn⟩
  uniformly_finite := by
    classical
    intro r
    obtain ⟨N,hN⟩ := D.uniformly_finite r
    refine ⟨N,fun p => ?_⟩
    obtain ⟨t,ht,hp⟩ := hN p.2
    refine ⟨t.image (fun x => (p.1,x)),Finset.card_image_le.trans ht,?_⟩
    intro q hq
    exact Finset.mem_image.mpr ⟨q.2,hp _ hq.2,Prod.ext hq.1 rfl⟩

theorem comp_parameter_iff {A : Set (P×X)} (p : P) (r : ℕ) (x y : X) :
    (D.parameterNear P).comp r A (p,x) (p,y) ↔ D.comp r {z | (p,z) ∈ A} x y := by
  constructor
  · intro h
    have hx : (p,x) ∈ A := h.1
    refine ⟨hx,?_⟩
    have H {v : P×X} (hh : Relation.ReflTransGen ((D.parameterNear P).edge r A) (p,x) v) :
        v.1 = p ∧ Relation.ReflTransGen (D.edge r {z | (p,z) ∈ A}) x v.2 := by
      induction hh with
      | refl => exact ⟨rfl,.refl⟩
      | @tail a b hab he ih =>
        have hb : b.1 = p := he.2.2.1.symm.trans ih.1
        refine ⟨hb,ih.2.tail ⟨?_,?_,he.2.2.2⟩⟩
        · have ha : (p,a.2)=a := Prod.ext ih.1.symm rfl
          change (p,a.2)∈A
          rw [ha]; exact he.1
        · have hb' : (p,b.2)=b := Prod.ext hb.symm rfl
          change (p,b.2)∈A
          rw [hb']; exact he.2.1
    exact (H h.2).2
  · intro h
    exact D.comp_map (fun z => (p,z)) (fun _ hz => hz)
      (by intro u v _ _ h; exact ⟨rfl,h⟩) h

end Parametric

section Selection
variable [StandardBorelSpace X]

private def flat_HirschProof_FiniteComponentColoring_bestIndex (A : Set X) (r : ℕ) (f : X → ℝ) (x : X) (i : ℕ) : Prop :=
  (x ∉ A ∧ i = 0) ∨
    (D.comp r A x (D.moves i x) ∧
      ∀ j : ℕ, D.comp r A x (D.moves j x) → f (D.moves i x) ≤ f (D.moves j x))

private theorem flat_HirschProof_FiniteComponentColoring_measurableSet_bestIndex {A : Set X} (hA : MeasurableSet A)
    (r : ℕ) {f : X → ℝ} (hf : Measurable f) (i : ℕ) :
    MeasurableSet {x | D.flat_HirschProof_FiniteComponentColoring_bestIndex A r f x i} := by
  have hC (j : ℕ) : MeasurableSet {x | D.comp r A x (D.moves j x)} :=
    (D.measurableSet_comp hA r).preimage (measurable_id.prodMk (D.measurable_moves j))
  have hL : MeasurableSet {x | x ∉ A ∧ i=0} := by
    by_cases h : i = 0
    · simp only [h,and_true]
      exact hA.compl
    · simp [h]
  apply hL.union
  apply (hC i).inter
  change MeasurableSet {x | ∀ j : ℕ,
    D.comp r A x (D.moves j x) → f (D.moves i x) ≤ f (D.moves j x)}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  convert (hC j).compl.union
    (measurableSet_le (hf.comp (D.measurable_moves i)) (hf.comp (D.measurable_moves j))) using 1
  ext x
  simp [imp_iff_not_or,Function.comp_def]

private theorem flat_HirschProof_FiniteComponentColoring_exists_bestIndex {A : Set X} {r R : ℕ}
    (hR : D.boundComp A r R) (f : X → ℝ) (x : X) :
    ∃ i, D.flat_HirschProof_FiniteComponentColoring_bestIndex A r f x i := by
  classical
  by_cases hx : x∈A
  · let C := {y | D.comp r A x y}
    have hC : C.Finite := (D.ball_finite R x).subset (fun _ h => hR h)
    have hnon : C.Nonempty := ⟨x,D.comp_refl hx⟩
    obtain ⟨v,hv,hmin⟩ := Set.exists_min_image C f hC hnon
    obtain ⟨i,hi⟩ := D.moves_cover (hR hv)
    refine ⟨i,Or.inr ⟨?_,?_⟩⟩
    · rw [hi]; exact hv
    · intro j hj
      rw [hi]
      exact hmin _ hj
  · exact ⟨0,Or.inl ⟨hx,rfl⟩⟩

/-- Borel choice of a common representative of each bounded component. -/
theorem exists_measurable_component_representative {A : Set X} {r R : ℕ}
    (hA : MeasurableSet A) (hR : D.boundComp A r R) :
    ∃ p : X → X, Measurable p ∧
      (∀ x ∈ A, D.comp r A x (p x)) ∧
      ∀ ⦃x y⦄, D.comp r A x y → p x = p y := by
  classical
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real X
  let w (x : X) := Nat.find (D.flat_HirschProof_FiniteComponentColoring_exists_bestIndex hR f x)
  let p (x : X) := D.moves (w x) x
  have hp (x : X) (hx : x∈A) : D.comp r A x (p x) ∧
      ∀ j, D.comp r A x (D.moves j x) → f (p x) ≤ f (D.moves j x) := by
    exact (Nat.find_spec (D.flat_HirschProof_FiniteComponentColoring_exists_bestIndex hR f x)).resolve_left (fun h => h.1 hx)
  have hmin {x y : X} (h : D.comp r A x y) : f (p x) ≤ f y := by
    obtain ⟨j,hj⟩ := D.moves_cover (hR h)
    rw [← hj] at h ⊢
    exact (hp x h.1).2 j h
  refine ⟨p,?_,fun x hx => (hp x hx).1,?_⟩
  · exact Measurable.find D.measurable_moves
      (fun i => D.flat_HirschProof_FiniteComponentColoring_measurableSet_bestIndex hA r hf.measurable i)
      (D.flat_HirschProof_FiniteComponentColoring_exists_bestIndex hR f)
  · intro x y h
    have hxp := (hp x (D.comp_start h)).1
    have hyp := (hp y (D.comp_end h)).1
    apply hf.injective
    exact le_antisymm (hmin (D.comp_trans h hyp))
      (hmin (D.comp_trans (D.comp_symm h) hxp))

end Selection

section Coding
variable [StandardBorelSpace X]

private def flat_HirschProof_FiniteComponentColoring_indexHit (p : X×X) (n : ℕ) : Prop :=
  D.moves n p.1 = p.2 ∨ ((∀ j, D.moves j p.1 ≠ p.2) ∧ n=0)

private theorem flat_HirschProof_FiniteComponentColoring_exists_indexHit (p : X×X) : ∃ n, D.flat_HirschProof_FiniteComponentColoring_indexHit p n := by
  by_cases h : ∃ n, D.moves n p.1 = p.2
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr ⟨fun j hj => h ⟨j,hj⟩,rfl⟩⟩

private theorem flat_HirschProof_FiniteComponentColoring_measurableSet_indexHit (n : ℕ) :
    MeasurableSet {p : X×X | D.flat_HirschProof_FiniteComponentColoring_indexHit p n} := by
  have hm (i : ℕ) : MeasurableSet {p : X×X | D.moves i p.1 = p.2} :=
    measurableSet_eq_fun ((D.measurable_moves i).comp measurable_fst) measurable_snd
  apply (hm n).union
  change MeasurableSet {p : X×X | (∀ j, D.moves j p.1 ≠ p.2) ∧ n=0}
  by_cases h : n = 0
  · have he : {p : X×X | (∀ j, D.moves j p.1 ≠ p.2) ∧ n=0} =
        ⋂ j : ℕ, {p : X×X | D.moves j p.1 = p.2}ᶜ := by
      ext p
      simp [h]
    rw [he]
    exact MeasurableSet.iInter fun j => (hm j).compl
  · simp [h]

private noncomputable def flat_HirschProof_FiniteComponentColoring_indexOf (p : X×X) : ℕ :=
  @Nat.find (D.flat_HirschProof_FiniteComponentColoring_indexHit p) (Classical.decPred _) (D.flat_HirschProof_FiniteComponentColoring_exists_indexHit p)

private theorem flat_HirschProof_FiniteComponentColoring_measurable_indexOf : Measurable D.flat_HirschProof_FiniteComponentColoring_indexOf := by
  classical
  exact measurable_find D.flat_HirschProof_FiniteComponentColoring_exists_indexHit D.flat_HirschProof_FiniteComponentColoring_measurableSet_indexHit

private theorem flat_HirschProof_FiniteComponentColoring_moves_indexOf {p : X×X} (h : ∃ j, D.moves j p.1 = p.2) :
    D.moves (D.flat_HirschProof_FiniteComponentColoring_indexOf p) p.1 = p.2 := by
  classical
  exact (Nat.find_spec (D.flat_HirschProof_FiniteComponentColoring_exists_indexHit p)).resolve_right (fun q =>
    let ⟨j,hj⟩ := h; q.1 j hj)

private noncomputable def flat_HirschProof_FiniteComponentColoring_useCode {d : ℕ} (L : List (Fin (d+1))) (p : X×X) :
    Fin (d+1) := L[D.flat_HirschProof_FiniteComponentColoring_indexOf p]?.getD 0

private theorem flat_HirschProof_FiniteComponentColoring_measurable_useCode {d : ℕ} (L : List (Fin (d+1))) :
    Measurable (D.flat_HirschProof_FiniteComponentColoring_useCode L) :=
  (measurable_of_countable (fun n : ℕ => L[n]?.getD 0)).comp D.flat_HirschProof_FiniteComponentColoring_measurable_indexOf

private def flat_HirschProof_FiniteComponentColoring_codedRegion {d : ℕ} (W : Set X) (s : ℕ)
    (L : List (Fin (d+1))) (i : Fin (d+1)) : Set (X×X) :=
  {p | D.comp s W p.1 p.2 ∧ D.flat_HirschProof_FiniteComponentColoring_useCode L p = i}

private theorem flat_HirschProof_FiniteComponentColoring_measurableSet_codedRegion {d : ℕ} {W : Set X} (hW : MeasurableSet W)
    (s : ℕ) (L : List (Fin (d+1))) (i : Fin (d+1)) :
    MeasurableSet (D.flat_HirschProof_FiniteComponentColoring_codedRegion W s L i) :=
  (D.measurableSet_comp hW s).inter ((D.flat_HirschProof_FiniteComponentColoring_measurable_useCode L) (measurableSet_singleton i))

private def flat_HirschProof_FiniteComponentColoring_validCode {d : ℕ} (W : Set X) (s r R : ℕ)
    (L : List (Fin (d+1))) (p : X) : Prop :=
  ∀ (i : Fin (d+1)) (a b : ℕ),
    (D.parameterNear X).comp r (D.flat_HirschProof_FiniteComponentColoring_codedRegion W s L i) (p,D.moves a p) (p,D.moves b p) →
    D.near R (D.moves a p) (D.moves b p)

private theorem flat_HirschProof_FiniteComponentColoring_measurableSet_validCode {d : ℕ} {W : Set X} (hW : MeasurableSet W)
    (s r R : ℕ) (L : List (Fin (d+1))) : MeasurableSet {p | D.flat_HirschProof_FiniteComponentColoring_validCode W s r R L p} := by
  change MeasurableSet {p | ∀ (i : Fin (d+1)) (a b : ℕ),
    (D.parameterNear X).comp r (D.flat_HirschProof_FiniteComponentColoring_codedRegion W s L i) (p,D.moves a p) (p,D.moves b p) →
    D.near R (D.moves a p) (D.moves b p)}
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  have hA : MeasurableSet {p | (D.parameterNear X).comp r (D.flat_HirschProof_FiniteComponentColoring_codedRegion W s L i)
      (p,D.moves a p) (p,D.moves b p)} :=
    ((D.parameterNear X).measurableSet_comp (D.flat_HirschProof_FiniteComponentColoring_measurableSet_codedRegion hW s L i) r).preimage
      ((measurable_id.prodMk (D.measurable_moves a)).prodMk (measurable_id.prodMk (D.measurable_moves b)))
  have hB : MeasurableSet {p | D.near R (D.moves a p) (D.moves b p)} :=
    (D.borel R).preimage ((D.measurable_moves a).prodMk (D.measurable_moves b))
  convert hA.compl.union hB using 1
  ext p
  simp [imp_iff_not_or]

private theorem flat_HirschProof_FiniteComponentColoring_exists_validCode {d s r R HW : ℕ} {A W : Set X}
    (hW : W ⊆ A) (hWc : D.boundComp W s HW)
    (V : Fin (d+1) → Set X) (hVcov : ∀ x ∈ A, ∃ i, x ∈ V i)
    (hVb : ∀ i, D.boundComp (V i) r R) (p : X) :
    ∃ L : List (Fin (d+1)), D.flat_HirschProof_FiniteComponentColoring_validCode W s r R L p := by
  classical
  let C := {x | D.comp s W p x}
  have hC : C.Finite := (D.ball_finite HW p).subset (fun x hx => hWc hx)
  let B := hC.toFinset.sup (fun x => D.flat_HirschProof_FiniteComponentColoring_indexOf (p,x))
  let f (x : X) : Fin (d+1) := if hx : x ∈ A then Classical.choose (hVcov x hx) else 0
  have hf {x : X} (hx : x ∈ A) : x ∈ V (f x) := by
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (hVcov x hx)
  let L := List.ofFn (fun i : Fin (B+1) => f (D.moves i.val p))
  have hL {x : X} (hx : x ∈ C) : D.flat_HirschProof_FiniteComponentColoring_useCode L (p,x) = f x := by
    have hle : D.flat_HirschProof_FiniteComponentColoring_indexOf (p,x) ≤ B := Finset.le_sup (f := fun x => D.flat_HirschProof_FiniteComponentColoring_indexOf (p,x))
      (hC.mem_toFinset.mpr hx)
    have hlt : D.flat_HirschProof_FiniteComponentColoring_indexOf (p,x) < L.length := by simpa only [L,List.length_ofFn] using Nat.lt_succ_of_le hle
    have hmove : D.moves (D.flat_HirschProof_FiniteComponentColoring_indexOf (p,x)) p = x :=
      D.flat_HirschProof_FiniteComponentColoring_moves_indexOf (D.moves_cover (hWc hx))
    simp only [flat_HirschProof_FiniteComponentColoring_useCode,List.getElem?_eq_getElem hlt,Option.getD_some,L,List.getElem_ofFn,hmove]
  refine ⟨L,?_⟩
  intro i a b h
  have hsub : {z | (p,z) ∈ D.flat_HirschProof_FiniteComponentColoring_codedRegion W s L i} ⊆ V i := by
    rintro x ⟨hx,hix⟩
    rw [hL hx] at hix
    exact hix ▸ hf (hW (D.comp_end hx))
  exact hVb i (D.comp_mono hsub le_rfl ((D.comp_parameter_iff p r _ _).mp h))

/-- A finite-component measurable piece admits the ordinary radius/range
cover bounds with measurable color sets. This realizes Lemma 4.3 by coding
the finite color assignments using the countable possible displacements. -/
theorem borel_cover_on_bounded_components {d r R s B : ℕ} {A W : Set X}
    (hW : W ⊆ A) (hWm : MeasurableSet W) (hWr : D.boundComp W s B) (hrs : r ≤ s)
    (V : Fin (d+1) → Set X) (hVcov : ∀ x ∈ A, ∃ i, x ∈ V i)
    (hVb : ∀ i, D.boundComp (V i) r R) :
    ∃ U : Fin (d+1) → Set X, (∀ i, U i ⊆ W) ∧ (∀ i, MeasurableSet (U i)) ∧
      (∀ x ∈ W, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R := by
  classical
  obtain ⟨p,hp,hpx,hpe⟩ := D.exists_measurable_component_representative hWm hWr
  obtain ⟨e,he⟩ := exists_surjective_nat (List (Fin (d+1)))
  have hEx (x : X×X) : ∃ n, D.flat_HirschProof_FiniteComponentColoring_validCode W s r R (e n) x.1 := by
    obtain ⟨L,hL⟩ := D.flat_HirschProof_FiniteComponentColoring_exists_validCode hW hWr V hVcov hVb x.1
    obtain ⟨n,rfl⟩ := he L
    exact ⟨n,hL⟩
  let idx (x : X×X) := Nat.find (hEx x)
  let c (x : X×X) := D.flat_HirschProof_FiniteComponentColoring_useCode (e (idx x)) x
  have hcm : Measurable c := Measurable.find (fun n => D.flat_HirschProof_FiniteComponentColoring_measurable_useCode (e n))
    (fun n => (D.flat_HirschProof_FiniteComponentColoring_measurableSet_validCode hWm s r R (e n)).preimage measurable_fst) hEx
  have idx_const (q u v : X) : idx (q,u) = idx (q,v) := by
    rfl
  let W' (i : Fin (d+1)) := {x∈W | c (p x,x) = i}
  refine ⟨W',fun _ _ hx => hx.1,fun i => ?_,fun x hx => ⟨c (p x,x),hx,rfl⟩,?_⟩
  · exact hWm.inter ((hcm.comp (hp.prodMk measurable_id)) (measurableSet_singleton i))
  · intro i x y hxy
    have hx : x∈W := (D.comp_start hxy).1
    have hy : y∈W := (D.comp_end hxy).1
    let q := p x
    let T := e (idx (q,x))
    have hq {z : X} (hz : D.comp r (W' i) x z) : p z = q :=
      (hpe (D.comp_mono (fun _ h => h.1) hrs hz)).symm
    have hW' {u : X} (hu : u∈W' i) (hh : p u = q) :
        u ∈ {z | (q,z) ∈ D.flat_HirschProof_FiniteComponentColoring_codedRegion W s T i} := by
      refine ⟨D.comp_symm (hh ▸ hpx u hu.1),?_⟩
      have hc : c (q,u)=i := hh ▸ hu.2
      simpa only [c,T,idx_const q u x] using hc
    have hpath : D.comp r {z | (q,z) ∈ D.flat_HirschProof_FiniteComponentColoring_codedRegion W s T i} x y := by
      have hxi : x ∈ W' i := hxy.1
      refine ⟨hW' hxi rfl,?_⟩
      have h := hxy.2
      clear hxy hy
      induction h with
      | refl => exact .refl
      | tail hpath hstep ih =>
        exact ih.tail ⟨hW' hstep.1 (hq ⟨hxi,hpath⟩),
          hW' hstep.2.1 (hq ⟨hxi,hpath.tail hstep⟩),hstep.2.2⟩
    have hvalid : D.flat_HirschProof_FiniteComponentColoring_validCode W s r R T q := Nat.find_spec (hEx (q,x))
    obtain ⟨a,ha⟩ := D.moves_cover (hWr (D.comp_symm (hpx x hx)))
    obtain ⟨b,hb⟩ := D.moves_cover (hWr (D.comp_symm
      (hq hxy ▸ hpx y hy)))
    change D.moves a q = x at ha
    change D.moves b q = y at hb
    rw [← ha,← hb] at hpath ⊢
    exact hvalid i a b ((D.comp_parameter_iff q r _ _).2 hpath)

end Coding
end BorelNear
end LocalHirschHyperfinite

end

/- Source: MetabelianProof.CoverSlots -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.CoverSlots

open Set LocalHirschHyperfinite PaletteWord

variable {G Γ X : Type*} [Group G] [Countable G] [CommGroup Γ] [Countable Γ]
variable [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

local instance slotAction : MulAction (G × Γ) (X × Γ) where
  smul g s := (g.1 • s.1, g.2 * s.2)
  one_smul s := Prod.ext (one_smul G s.1) (one_mul s.2)
  mul_smul g k s := Prod.ext (mul_smul g.1 k.1 s.1) (mul_assoc g.2 k.2 s.2)

local instance slotMeasurableAction : MeasurableConstSMul (G × Γ) (X × Γ) :=
  ⟨fun g => ((measurable_const_smul g.1).comp measurable_fst).prodMk
    ((measurable_of_countable (fun v : Γ => g.2 * v)).comp measurable_snd)⟩

variable (F : Finset G) (π : G → Γ)

private noncomputable def flat_MetabelianProof_CoverSlots_tags : Finset (G × Γ) := by
  classical
  exact F.image (fun g => (g,(π g)⁻¹))

private theorem flat_MetabelianProof_CoverSlots_tags_inv (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹) :
    ∀ ⦃g⦄, g ∈ flat_MetabelianProof_CoverSlots_tags F π → g⁻¹ ∈ flat_MetabelianProof_CoverSlots_tags F π := by
  classical
  intro u hu
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨g⁻¹,hF g hg,by simp [hπ g hg]⟩

noncomputable def near (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹) :
    BorelNear (X × Γ) := wordNear (flat_MetabelianProof_CoverSlots_tags F π) (flat_MetabelianProof_CoverSlots_tags_inv F π hF hπ)

theorem near_one_iff {hF : ∀ g ∈ F, g⁻¹ ∈ F} {hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹}
    {u v : X × Γ} : (near F π hF hπ).near 1 u v ↔ u = v ∨
      ∃ g ∈ F, g • u.1 = v.1 ∧ u.2 * (π g)⁻¹ = v.2 := by
  classical
  change (wordNear (flat_MetabelianProof_CoverSlots_tags F π) _).near 1 u v ↔ _
  rw [wordNear_near_iff]
  constructor
  · rintro ⟨a,⟨w,hw,hTags,rfl⟩,hEq⟩
    cases w with
    | nil => exact Or.inl (by simpa using hEq)
    | cons t w =>
      have hw' : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
      subst w
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp (hTags _ List.mem_cons_self)
      simp only [List.prod_cons,List.prod_nil,mul_one] at hEq
      change (g • u.1, (π g)⁻¹ * u.2) = v at hEq
      exact Or.inr ⟨g,hg,congrArg Prod.fst hEq, by simpa only [mul_comm] using congrArg Prod.snd hEq⟩
  · rintro (rfl | ⟨g,hg,hx,hv⟩)
    · exact ⟨1,word_one _ _,one_smul _ _⟩
    · refine ⟨(g,(π g)⁻¹),isWord_single (Finset.mem_image.mpr ⟨g,hg,rfl⟩),?_⟩
      change (g • u.1,(π g)⁻¹ * u.2) = v
      exact Prod.ext hx ((mul_comm _ _).trans hv)

variable (U : Set X) (V : Finset Γ) (σ : Γ → G)

def domain : Set (X × Γ) := U ×ˢ (V : Set Γ)

def associated (s : X × Γ) : X := σ s.2 • s.1

theorem measurable_associated : Measurable (associated σ (X := X)) := by
  intro A hA
  have he : (associated σ (X := X)) ⁻¹' A =
      ⋃ v : Γ, (fun s : X × Γ => σ v • s.1) ⁻¹' A ∩ Prod.snd ⁻¹' {v} := by
    ext s
    simp only [associated, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨s.2,h,rfl⟩, fun ⟨v,h,hv⟩ => hv ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun v => (hA.preimage ((measurable_const_smul (σ v)).comp measurable_fst)).inter
    ((measurableSet_singleton v).preimage measurable_snd)

variable {F π U V σ}
variable {hF : ∀ g ∈ F, g⁻¹ ∈ F} {hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹}

theorem comp_associated {D : BorelNear X} {W : Set X} {a b : ℕ}
    (hW : MapsTo (associated σ) (domain U V) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → v ∈ V →
      v * (π g)⁻¹ ∈ V → g ∈ F →
      D.near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : D.boundComp W a b) {s t : X × Γ}
    (hst : (near F π hF hπ).comp 1 (domain U V) s t) :
    D.near b (associated σ s) (associated σ t) := by
  apply hD
  apply (near F π hF hπ).comp_map (associated σ) hW _ hst
  intro u v hu hv huv
  rcases (near_one_iff F π).mp huv with rfl | ⟨g,hg,hx,hv'⟩
  · exact D.refl _ _
  · have hp : (g • u.1,u.2 * (π g)⁻¹) = v := Prod.ext hx hv'
    rw [← hp]
    exact hstep hu.1 (hx.symm ▸ hv.1) hu.2 (hv'.symm ▸ hv.2) hg

theorem exists_component_representative {D : BorelNear X} {W : Set X} {a b : ℕ}
    (hU : MeasurableSet U) (hW : MapsTo (associated σ) (domain U V) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → v ∈ V →
      v * (π g)⁻¹ ∈ V → g ∈ F →
      D.near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : D.boundComp W a b) :
    ∃ rep : X × Γ → X, Measurable rep ∧
      (∀ t ∈ domain U V, D.near b (associated σ t) (rep t)) ∧
      ∀ ⦃s t⦄, (near F π hF hπ).comp 1 (domain U V) s t → rep s = rep t := by
  classical
  let N := near F π hF hπ (X := X)
  have hMaps {s t : X × Γ} (hst : N.comp 1 (domain U V) s t) :
      D.near b (associated σ s) (associated σ t) := comp_associated hW hstep hD hst
  obtain ⟨n,hn⟩ := D.uniformly_finite b
  have hSmall : N.boundComp (domain U V) 1 (n*V.card) := by
    simpa only [one_mul] using N.boundComp_of_small (r := 1) (A := domain U V) (N := n*V.card) (by
      intro s
      obtain ⟨Uₛ,hUs,hC⟩ := hn (associated σ s)
      let t := (Uₛ.product V).image (fun p => ((σ p.2)⁻¹ • p.1,p.2))
      refine ⟨t,(Finset.card_image_le.trans (by
        change (Uₛ ×ˢ V).card ≤ _
        rw [Finset.card_product]
        exact Nat.mul_le_mul_right _ hUs)),?_⟩
      intro z hsz
      refine Finset.mem_image.mpr ⟨(associated σ z,z.2),
        Finset.mem_product.mpr ⟨hC _ (hMaps hsz),(N.comp_end hsz).2⟩,?_⟩
      exact Prod.ext (inv_smul_smul _ _) rfl)
  obtain ⟨p,hp,hpt,hpc⟩ := N.exists_measurable_component_representative
    (hU.prod (MeasurableSet.of_discrete (s := (V : Set Γ)))) hSmall
  exact ⟨associated σ ∘ p,(measurable_associated σ).comp hp,
    fun t ht => hMaps (hpt t ht), fun s t hst => congrArg (associated σ) (hpc hst)⟩

end MetabelianHyperfinite.CoverSlots

end

/- Source: MetabelianProof.CoreStages -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

section FinitelyGenerated

theorem fg_subgroup_of_fg_commGroup {B : Type*} [CommGroup B] [Group.FG B]
    (P : Subgroup B) : P.FG := by
  letI : AddGroup.FG (Additive B) := AddGroup.fg_def.mpr
    ((Subgroup.fg_iff_add_fg (⊤ : Subgroup B)).mp (Group.fg_def.mp inferInstance))
  letI : Module.Finite ℤ (Additive B) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hp : P.toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  exact (Subgroup.fg_iff_add_fg P).mpr
    (by simpa using (Submodule.fg_iff_addSubgroup_fg P.toAddSubgroup.toIntSubmodule).mp hp)

theorem fg_of_le_fg_commGroup {B : Type*} [CommGroup B]
    {P Q : Subgroup B} (hPQ : P ≤ Q) (hQ : Q.FG) : P.FG := by
  letI : Group.FG Q := (Group.fg_iff_subgroup_fg Q).mpr hQ
  let K := P.comap Q.subtype
  have hK : K.FG := fg_subgroup_of_fg_commGroup K
  have hm : K.map Q.subtype = P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hPQ hx⟩,hx,rfl⟩
  rw [← hm]
  classical
  obtain ⟨T,hT⟩ := hK
  exact ⟨T.image Q.subtype, by rw [← hT, Q.subtype.map_closure, Finset.coe_image]⟩

private theorem flat_MetabelianProof_CoreStages_countable_fg_subgroups (B : Type*) [Group B] [Countable B] :
    Countable {D : Subgroup B // D.FG} := by
  let f (t : Finset B) : {D : Subgroup B // D.FG} := ⟨Subgroup.closure (t : Set B), ⟨t,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨D,⟨t,ht⟩⟩
    exact ⟨t,Subtype.ext ht⟩
  exact hf.countable

end FinitelyGenerated

namespace QuotientStages

variable {G : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
variable [IsMulCommutative (G ⧸ A)]

/-- Countability and commutativity give the increasing finite-generation stages
and the stagewise subgroup codes used in the construction. -/
noncomputable def ofCountable (A : Subgroup G) [A.Normal] [IsMulCommutative (G ⧸ A)] :
    QuotientStages G A := by
  classical
  let B := G ⧸ A
  letI : Countable B := (QuotientGroup.mk'_surjective A).countable
  letI : CommGroup B := { (inferInstance : Group B) with mul_comm := mul_comm' }
  let e : ℕ → B := Classical.choose (exists_surjective_nat B)
  have he : Function.Surjective e := Classical.choose_spec (exists_surjective_nat B)
  let S (n : ℕ) := (Finset.range (n+1)).image e
  let stage (n : ℕ) := Subgroup.closure (S n : Set B)
  have hfg (n : ℕ) : (stage n).FG := ⟨S n,rfl⟩
  have hStageSub (n : ℕ) (P : {K : Subgroup B // K ≤ stage n}) : P.val.FG :=
    fg_of_le_fg_commGroup P.property (hfg n)
  have hcount (n : ℕ) : Countable {K : Subgroup B // K ≤ stage n} := by
    letI := flat_MetabelianProof_CoreStages_countable_fg_subgroups B
    exact Function.Injective.countable
      (f := fun P : {K : Subgroup B // K ≤ stage n} => (⟨P.val,hStageSub n P⟩ : {D : Subgroup B // D.FG}))
      (fun _ _ h => Subtype.ext (congrArg (fun P : {D : Subgroup B // D.FG} => P.val) h))
  let code (n : ℕ) : {K : Subgroup B // K ≤ stage n} → ℕ :=
    letI := hcount n
    Classical.choose (exists_injective_nat _)
  have code_inj (n : ℕ) : Function.Injective (code n) := by
    letI := hcount n
    exact Classical.choose_spec (exists_injective_nat _)
  let generators (n : ℕ) (P : {K : Subgroup B // K ≤ stage n}) : List B :=
    if P.val = ⊥ then [] else (Classical.choose (hStageSub n P)).toList
  refine {
    stage := stage
    increasing := ?_
    exhaustive := ?_
    finitelyGenerated := hfg
    code := fun n P => code n P + 1
    positiveCode := by intros; omega
    injectiveCode := fun n x y h => code_inj n (Nat.add_right_cancel h)
    generators := generators
    generate := ?_
    generatorsBottom := fun n => by simp [generators] }
  · intro n m hnm
    apply Subgroup.closure_mono
    intro x hx
    exact Finset.mem_image.mpr (by
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
      exact ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hnm)),he⟩)
  · intro q
    obtain ⟨n,rfl⟩ := he q
    exact ⟨n,Subgroup.subset_closure (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  · intro n P
    by_cases hb : P.val = ⊥
    · simp [generators,hb]
    · have he : {q | q ∈ generators n P} = ((Classical.choose (hStageSub n P) : Finset B) : Set B) := by
        ext q
        simp [generators,hb]
      rw [he]
      exact Classical.choose_spec (hStageSub n P)

variable (Q : QuotientStages G A)
variable {X : Type*} [MulAction G X]

theorem kernel_le_ambient (n : ℕ) : A ≤ Q.ambient n := by
  intro g hg
  change QuotientGroup.mk' A g ∈ Q.stage n
  have he : QuotientGroup.mk' A g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
  rw [he]
  exact (Q.stage n).one_mem

theorem ambient_mono : Monotone Q.ambient :=
  fun _ _ h g hg => Q.increasing h hg

theorem ambient_exhaustive (g : G) : ∃ n, g ∈ Q.ambient n :=
  Q.exhaustive (QuotientGroup.mk' A g)

private theorem flat_MetabelianProof_CoreStages_projected_smul (x : X) (g : G) :
    (MulAction.stabilizer G (g • x)).map (QuotientGroup.mk' A) =
       (MulAction.stabilizer G x).map (QuotientGroup.mk' A) := by
  let π := QuotientGroup.mk' A
  have hincl (x : X) (g : G) : (MulAction.stabilizer G x).map π ≤
      (MulAction.stabilizer G (g • x)).map π := by
    rintro q ⟨u, hu, rfl⟩
    refine ⟨g*u*g⁻¹, ?_, ?_⟩
    · apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul,inv_smul_smul,mul_smul,(MulAction.mem_stabilizer_iff.mp hu)]
    · rw [map_mul, map_mul, map_inv, mul_comm' (π g) (π u), mul_assoc, mul_inv_cancel, mul_one]
  exact le_antisymm (by simpa only [inv_smul_smul] using hincl (g • x) g⁻¹) (hincl x g)

theorem projectedStabilizer_smul' (n : ℕ) (x : X) (g : G) :
    Q.projectedStabilizer n (g • x) = Q.projectedStabilizer n x := by
  apply Subtype.ext
  simp only [projectedStabilizer, flat_MetabelianProof_CoreStages_projected_smul]

theorem witness_of_univ (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    ∃ b, Q.HasWitness L n Set.univ x b := by
  classical
  let π := QuotientGroup.mk' A
  have lift (T : List (G ⧸ A))
      (hT : ∀ q ∈ T, q ∈ (MulAction.stabilizer G x).map π) :
      ∃ w : List G, w.map π = T ∧ ∀ g ∈ w, g • x = x := by
    induction T with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons a T ih =>
      obtain ⟨g,hg,hp⟩ := hT a (by simp)
      obtain ⟨w,hw,hfix⟩ := ih (fun q hq => hT q (by simp [hq]))
      refine ⟨g::w, by simp only [List.map_cons,hp,hw], ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact MulAction.mem_stabilizer_iff.mp hg
      · exact hfix v hv
  have hgen (q : G ⧸ A) (hq : q ∈ Q.generators n (Q.projectedStabilizer n x)) :
      q ∈ (MulAction.stabilizer G x).map π := by
    have hmem : q ∈ Subgroup.closure {q | q ∈ Q.generators n (Q.projectedStabilizer n x)} :=
      Subgroup.subset_closure hq
    rw [Q.generate] at hmem
    exact hmem.2
  obtain ⟨w,hw,hfix⟩ := lift _ hgen
  refine ⟨w.toFinset.sup L.len, w, hw, fun g hg => ⟨mem_univ _, hfix g hg, ?_⟩⟩
  exact Finset.le_sup (f := L.len) (List.mem_toFinset.mpr hg)

theorem witness_at_stabilizerHeight (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    Q.HasWitness L n Set.univ x (Q.stabilizerHeight L n x) := by
  let W := {b | Q.HasWitness L n Set.univ x b}
  have hW : W.Nonempty := Q.witness_of_univ L n x
  have hMin : Q.HasWitness L n Set.univ x (sInf W) := csInf_mem hW
  obtain ⟨w,hw,hL⟩ := hMin
  refine ⟨w,hw,fun g hg => ?_⟩
  obtain ⟨hu,hfix,hlen⟩ := hL g hg
  exact ⟨hu,hfix,hlen.trans (le_max_right _ _)⟩

theorem stabilizerHeight_code_le (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    Q.code n (Q.projectedStabilizer n x) ≤ Q.stabilizerHeight L n x := le_max_left _ _

theorem stabilizerHeight_le_height (L : ProperIntegerLength G) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (x : X) : Q.stabilizerHeight L n x ≤ Q.height L m x :=
  Finset.le_sup (f := fun j => Q.stabilizerHeight L j x) (Finset.mem_Icc.mpr ⟨hn,hnm⟩)

theorem height_mono (L : ProperIntegerLength G) {n m : ℕ} (hnm : n ≤ m) :
    Q.height L n (X := X) ≤ Q.height L m := by
  intro x
  apply Finset.sup_le
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  exact Q.stabilizerHeight_le_height L h₁ (h₂.trans hnm) x

theorem witness_conjugate (L : ProperIntegerLength G) (n : ℕ) (W : Set G)
    (g : G) (x : X) {b : ℕ} (hb : Q.HasWitness L n W x b) :
    Q.HasWitness L n ((fun w => g*w*g⁻¹) '' W) (g • x) (b + 2*L.len g) := by
  rcases hb with ⟨w,hw,hW⟩
  let ψ (u : G) := g*u*g⁻¹
  refine ⟨w.map ψ, ?_, ?_⟩
  · rw [List.map_map]
    have he : ⇑(QuotientGroup.mk' A) ∘ ψ = ⇑(QuotientGroup.mk' A) := by
      funext u
      simp only [Function.comp_apply, ψ, map_mul, map_inv]
      rw [mul_comm' (QuotientGroup.mk' A g) (QuotientGroup.mk' A u),mul_assoc,mul_inv_cancel,mul_one]
    rw [he, hw, Q.projectedStabilizer_smul']
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hv',hfix,hlen⟩ := hW v hv
    refine ⟨⟨v,hv',rfl⟩,by simp only [ψ,mul_smul,inv_smul_smul,hfix],?_⟩
    have h₁ := L.len_mul g v
    have h₂ := L.len_mul (g*v) g⁻¹
    rw [L.len_inv] at h₂
    dsimp [ψ]
    omega

theorem stabilizerHeight_regular (L : ProperIntegerLength G) (n : ℕ) (x : X) (g : G) :
    Q.stabilizerHeight L n (g • x) ≤ Q.stabilizerHeight L n x + 2 * L.len g := by
  have hW := Q.witness_conjugate L n Set.univ g x (Q.witness_at_stabilizerHeight L n x)
  obtain ⟨w,hw,hL⟩ := hW
  have hUniv : Q.HasWitness L n Set.univ (g • x) (Q.stabilizerHeight L n x + 2*L.len g) :=
    ⟨w,hw,fun u hu => ⟨mem_univ _, (hL u hu).2⟩⟩
  unfold stabilizerHeight
  apply max_le
  · rw [Q.projectedStabilizer_smul']
    exact (Q.stabilizerHeight_code_le L n x).trans (Nat.le_add_right _ _)
  · exact csInf_le (OrderBot.bddBelow _) hUniv

theorem height_regular (L : ProperIntegerLength G) (m : ℕ) :
    HeightRegular L (Q.height L m (X := X)) := by
  intro g x
  apply Finset.sup_le
  intro n hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
  exact (Q.stabilizerHeight_regular L n x g).trans
    (Nat.add_le_add_right (Q.stabilizerHeight_le_height L h₁ h₂ x) _)

end QuotientStages
end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoreStageBorel -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.QuotientStages

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
variable [MulAction G X] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]
variable (Q : QuotientStages G A)

theorem measurableSet_mem_projectedStabilizer (n : ℕ) (q : G ⧸ A) :
    MeasurableSet {x : X | q ∈ (Q.projectedStabilizer n x).val} := by
  classical
  by_cases h : q ∈ Q.stage n
  · have he : {x : X | q ∈ (Q.projectedStabilizer n x).val} =
        ⋃ g : {g : G // QuotientGroup.mk' A g = q}, {x : X | g.val • x = x} := by
      ext x
      change (q ∈ Q.stage n ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A)) ↔ _
      simp only [Subgroup.mem_inf, h, true_and, Subgroup.mem_map,
        MulAction.mem_stabilizer_iff, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨g,hg,hp⟩ => ⟨⟨g,hp⟩,hg⟩, fun ⟨g,hg⟩ => ⟨g.val,hg,g.property⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun g => measurableSet_eq_fun (measurable_const_smul g.val) measurable_id
  · have he : {x : X | q ∈ (Q.projectedStabilizer n x).val} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => h ((Q.projectedStabilizer n x).property hx)
    rw [he]
    exact MeasurableSet.empty

theorem measurableSet_projectedStabilizer_eq (n : ℕ) (P : {K : Subgroup (G ⧸ A) // K ≤ Q.stage n}) :
    MeasurableSet {x : X | Q.projectedStabilizer n x = P} := by
  classical
  letI : Countable (G ⧸ A) := (QuotientGroup.mk'_surjective A).countable
  have he : {x : X | Q.projectedStabilizer n x = P} =
      ⋂ q : G ⧸ A, {x : X | q ∈ (Q.projectedStabilizer n x).val ↔ q ∈ P.val} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h q => by rw [h], fun h => Subtype.ext (Subgroup.ext h)⟩
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases h : q ∈ P.val
  · simpa only [h, iff_true] using Q.measurableSet_mem_projectedStabilizer (X := X) n q
  · rw [show {x : X | q ∈ (Q.projectedStabilizer n x).val ↔ q ∈ P.val} =
      {x : X | q ∈ (Q.projectedStabilizer n x).val}ᶜ by ext; simp [h]]
    exact (Q.measurableSet_mem_projectedStabilizer (X := X) n q).compl

theorem measurable_code (n : ℕ) :
    Measurable (fun x : X => Q.code n (Q.projectedStabilizer n x)) := by
  classical
  letI : Countable {K : Subgroup (G ⧸ A) // K ≤ Q.stage n} := (Q.injectiveCode n).countable
  apply measurable_to_countable'
  intro b
  change MeasurableSet {x : X | Q.code n (Q.projectedStabilizer n x) = b}
  let StageSubgroup := {K : Subgroup (G ⧸ A) // K ≤ Q.stage n}
  have he : {x : X | Q.code n (Q.projectedStabilizer n x) = b} =
      ⋃ P : {K : StageSubgroup // Q.code n K = b},
        {x : X | Q.projectedStabilizer n x = P.val} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, fun ⟨P,h⟩ => by rw [h]; exact P.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun P => Q.measurableSet_projectedStabilizer_eq n P.val

/-- The label set is fixed in the group. Only its length bound depends on the point. -/
theorem measurableSet_hasWitness (L : ProperIntegerLength G) (n : ℕ) (W : Set G)
    {b : X → ℕ} (hb : Measurable b) : MeasurableSet {x : X | Q.HasWitness L n W x (b x)} := by
  classical
  letI : Countable {K : Subgroup (G ⧸ A) // K ≤ Q.stage n} := (Q.injectiveCode n).countable
  let Word (P : {K : Subgroup (G ⧸ A) // K ≤ Q.stage n}) :=
    {w : List G // w.map (QuotientGroup.mk' A) = Q.generators n P ∧ ∀ g ∈ w, g ∈ W}
  have he : {x : X | Q.HasWitness L n W x (b x)} =
      ⋃ P, ⋃ w : Word P, {x : X | Q.projectedStabilizer n x = P} ∩
        ⋂ g : {g : G // g ∈ w.val}, {x : X | g.val • x = x ∧ L.len g.val ≤ b x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨w,hw,hW⟩
      exact ⟨_,⟨w,hw,fun g hg => (hW g hg).1⟩,rfl,fun g => (hW g.val g.property).2⟩
    · rintro ⟨P,w,he,hfix⟩
      refine ⟨w.val,by rw [he]; exact w.property.1,?_⟩
      exact fun g hg => ⟨w.property.2 g hg,hfix ⟨g,hg⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun P => MeasurableSet.iUnion fun w =>
    (Q.measurableSet_projectedStabilizer_eq n P).inter (MeasurableSet.iInter fun g => ?_)
  exact (measurableSet_eq_fun (measurable_const_smul g.val) measurable_id).inter
    (hb (measurableSet_Ici : MeasurableSet (Ici (L.len g.val))))

private theorem flat_MetabelianProof_CoreStageBorel_measurable_nat_sublevel {f : X → ℕ}
    (h : ∀ n, MeasurableSet {x | f x ≤ n}) : Measurable f := by
  apply measurable_to_countable'
  intro n
  change MeasurableSet {x | f x = n}
  cases n with
  | zero => simpa only [Nat.le_zero] using h 0
  | succ n =>
    rw [show {x | f x = n + 1} = {x | f x ≤ n + 1} \ {x | f x ≤ n} by
      ext x; simp only [mem_ofPred_eq, mem_diff]; omega]
    exact (h _).diff (h _)

variable [IsMulCommutative (G ⧸ A)]

theorem measurable_stabilizerHeight (L : ProperIntegerLength G) (n : ℕ) :
    Measurable (Q.stabilizerHeight L n (X := X)) := by
  apply flat_MetabelianProof_CoreStageBorel_measurable_nat_sublevel
  intro b
  have he : {x : X | Q.stabilizerHeight L n x ≤ b} =
      {x : X | Q.code n (Q.projectedStabilizer n x) ≤ b} ∩
      {x : X | Q.HasWitness L n Set.univ x b} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro hl
      obtain ⟨w,hw,hL⟩ := Q.witness_at_stabilizerHeight L n x
      exact ⟨(Q.stabilizerHeight_code_le L n x).trans hl,
        w,hw,fun g hg => ⟨(hL g hg).1,(hL g hg).2.1,(hL g hg).2.2.trans hl⟩⟩
    · intro ⟨hc,hw⟩
      exact max_le hc (csInf_le (OrderBot.bddBelow _) hw)
  rw [he]
  exact ((Q.measurable_code n) (measurableSet_Iic : MeasurableSet (Iic b))).inter
    (Q.measurableSet_hasWitness L n Set.univ (measurable_const (a := b)))

theorem measurable_height (L : ProperIntegerLength G) (m : ℕ) :
    Measurable (Q.height L m (X := X)) := by
  apply flat_MetabelianProof_CoreStageBorel_measurable_nat_sublevel
  intro b
  have he : {x : X | Q.height L m x ≤ b} =
      ⋂ n : (Finset.Icc 1 m : Set ℕ), {x : X | Q.stabilizerHeight L n.val x ≤ b} := by
    ext x
    simp only [height, mem_ofPred_eq, Finset.sup_le_iff, mem_iInter]
    exact ⟨fun h n => h n.val n.property,fun h n hn => h ⟨n,hn⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun n => (Q.measurable_stabilizerHeight L n.val)
    (measurableSet_Iic : MeasurableSet (Iic b))

end MetabelianHyperfinite.QuotientStages

end

/- Source: MetabelianProof.CoverCut -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite PaletteWord

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable {A : Subgroup G} [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]

/-- The finite-grid cutting input used by the cover construction. -/
def HasAbelianCut (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    (A : Subgroup G) [A.Normal] : Prop :=
  ∀ (Qm P : Subgroup (G ⧸ A)), Qm.FG → P ≤ Qm →
  ∀ (D : Subgroup G), D.FG → D ≤ A →
  ∀ (J S : Finset G), 1 ∈ J → (∀ g ∈ J, g⁻¹ ∈ J) → (∀ g ∈ J, g ∈ D) →
    1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) → (∀ g ∈ S, QuotientGroup.mk' A g ∈ Qm) →
  ∀ (Y : Set X), MeasurableSet Y →
    (∀ x ∈ Y, Qm ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) = P) →
  ∀ (L₀ : Finset G), (∀ g ∈ L₀, g ∈ A) →
    (∀ s ∈ S, ∀ t ∈ S, QuotientGroup.mk' A (s*t) ∈ P → ∀ y ∈ Y, moveRel (L₀ : Set G) y ((s*t) • y)) →
  ∃ (F : Fin (2 ^ abelianRank D) → CellFamily G X) (L : Finset G) (N : ℕ),
    (∀ g ∈ L, g ∈ A) ∧
    (∀ i, (F i).support ⊆ Y ∧ (F i).Separated (moveRel (S : Set G)) ∧
      ∀ x y, (F i).rel x y → moveRel (L : Set G) x y) ∧
    let R := Y \ (⋃ i, (F i).support)
    ∀ x ∈ R,
      let C := {y : X | y ∈ R ∧ Relation.ReflTransGen
        (fun z w : X => z ∈ R ∧ w ∈ R ∧ moveRel (J : Set G) z w) x y}
      C.Finite ∧ C.ncard ≤ N

theorem boundedLabels_of_finite_moves (L : ProperIntegerLength G) (h : X → ℕ)
    (C : Set G) {S : Set G} (hS : S.Finite) (hSC : S ⊆ C) (F : CellFamily G X)
    (hF : F.rel ≤ moveRel S) : HasBoundedLabels L h C F.rel := by
  classical
  have bound (g : G) (hg : g ∈ S) : L.len g ≤ hS.toFinset.sup L.len :=
    Finset.le_sup (hS.mem_toFinset.mpr hg)
  refine ⟨fun _ => hS.toFinset.sup L.len,monotone_const,fun x y hxy => ?_⟩
  obtain ⟨g,hg,he⟩ := hF x y hxy
  obtain ⟨k,hk,hf⟩ := hF y x (F.symm hxy)
  exact ⟨⟨g,hSC hg,he,bound g hg⟩,⟨k,hSC hk,hf,bound k hk⟩⟩

variable {Γ : Type*}

variable (Q : QuotientStages G A)

/-- Pull the cut families back to their roots and retain the bound on the
surviving horizontal components. -/
theorem cover_cut (cut : HasAbelianCut G X A) (L : ProperIntegerLength G)
    (m : ℕ) (P : {P : Subgroup (G ⧸ A) // P ≤ Q.stage m})
    (H : Subgroup G) (hH : H.FG) (hHA : H ≤ A)
    (B : Finset G) (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (hBH : ∀ g ∈ B, g ∈ H) (a : ℕ)
    (U : Set X) (hU : MeasurableSet U) (V : Finset Γ) (hV : V.Nonempty) (σ : Γ → G)
    (hσ : ∀ v ∈ V, σ v ∈ Q.ambient m)
    (S₀ : Finset G) (hS₁ : 1 ∈ S₀) (hSinv : ∀ g ∈ S₀, g⁻¹ ∈ S₀)
    (hSQ : ∀ g ∈ S₀, g ∈ Q.ambient m)
    (hP : ∀ x ∈ U, Q.projectedStabilizer m x = P)
    (L₀ : Finset G) (hL₀ : ∀ g ∈ L₀, g ∈ A)
    (hFix : ∀ s ∈ stackedTestLabels V σ (S₀ : Set G), ∀ t ∈ stackedTestLabels V σ (S₀ : Set G),
      QuotientGroup.mk' A (s*t) ∈ P.val → ∀ y ∈ slotImage U V σ, moveRel (L₀ : Set G) y ((s*t) • y)) :
    ∃ (aux : Fin (2 ^ abelianRank H) → CellFamily G X) (Z : Set X) (b : ℕ),
      (∀ i, (aux i).support ⊆ U ∧ (aux i).Separated (moveRel (S₀ : Set G)) ∧
        HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) (aux i).rel) ∧
      (∀ x ∈ U, (∀ i, x ∉ (aux i).support) → ∀ v ∈ V, σ v • x ∈ Z) ∧
      (wordNear B hB).boundComp Z a b := by
  classical
  let Y := slotImage U V σ
  let S := (stackedTestLabels_finite V σ S₀.finite_toSet).toFinset
  have hS (g : G) : g ∈ S ↔ g ∈ stackedTestLabels V σ (S₀ : Set G) := Set.Finite.mem_toFinset _
  have hS₀ : (1 : G) ∈ S := by
    obtain ⟨v,hv⟩ := hV
    exact (hS 1).mpr ⟨v,hv,v,hv,1,hS₁,by simp⟩
  have hSi (g : G) (hg : g ∈ S) : g⁻¹ ∈ S := by
    obtain ⟨v,hv,w,hw,s,hs,rfl⟩ := (hS g).mp hg
    exact (hS _).mpr ⟨w,hw,v,hv,s⁻¹,hSinv s hs,by simp [mul_assoc]⟩
  have hSQ' (g : G) (hg : g ∈ S) : QuotientGroup.mk' A g ∈ Q.stage m := by
    obtain ⟨v,hv,w,hw,s,hs,rfl⟩ := (hS g).mp hg
    exact (Q.ambient m).mul_mem ((Q.ambient m).mul_mem (hσ v hv) (hSQ s hs)) ((Q.ambient m).inv_mem (hσ w hw))
  have hPY (x : X) (hx : x ∈ Y) :
      Q.stage m ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) = P.val := by
    obtain ⟨y,hy,v,_,rfl⟩ := hx
    exact congrArg Subtype.val ((Q.projectedStabilizer_smul' m y (σ v)).trans (hP y hy))
  let J := ball B a
  have hJ (g : G) : g ∈ J ↔ IsWord B a g := mem_ball B a g
  obtain ⟨Fc,T,N,hT,hFc,hBound⟩ := cut (Q.stage m) P.val (Q.finitelyGenerated m) P.property
    H hH hHA J S ((hJ 1).mpr (word_one _ _))
    (fun g hg => (hJ _).mpr (word_inv hB ((hJ _).mp hg)))
    (fun g hg => word_mem_subgroup H hBH ((hJ _).mp hg))
    hS₀ hSi hSQ' Y (measurableSet_slotImage hU V σ) hPY L₀ hL₀
    (fun s hs t ht hp => hFix s ((hS _).mp hs) t ((hS _).mp ht) hp)
  have ht (i : Fin (2 ^ abelianRank H)) : (Fc i).Separated (moveRel (stackedTestLabels V σ (S₀ : Set G))) := by
    intro x y hx hy hxy
    apply (hFc i).2.1 hx hy
    exact moveRel_subset (fun _ hg => (hS _).mpr hg) _ _ hxy
  let aux i := CellFamily.pullbackFinite U hU V σ (S₀ : Set G) hS₁ (Fc i) (ht i)
  let Z := Y \ (⋃ i, (Fc i).support)
  let D := wordNear B hB (X := X)
  refine ⟨aux,Z,a*N,?_,?_,?_⟩
  · intro i
    refine ⟨fun _ hx => hx.1,CellFamily.pullbackFinite_separated U hU V σ _ hS₁ _ (ht i),?_⟩
    refine boundedLabels_of_finite_moves L (Q.height L m) _ (pulledLabels_finite V σ T.finite_toSet)
      ?_ (aux i) ?_
    · rintro _ ⟨v,hv,w,hw,g,hg,rfl⟩
      exact (Q.ambient m).mul_mem ((Q.ambient m).mul_mem ((Q.ambient m).inv_mem (hσ v hv))
        (Q.kernel_le_ambient m (hT g hg))) (hσ w hw)
    · exact CellFamily.pullbackFinite_moveRel U hU V σ _ hS₁ _ (ht i) ((hFc i).2.2)
  · intro x hx hn v hv
    refine ⟨mem_slotImage hv hx,?_⟩
    intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hn i ⟨hx,v,hv,hi⟩
  · apply D.boundComp_of_small
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨hFin,hCard⟩ := hBound x hx
      have hGraph : D.edge a Z = (fun z w : X => z ∈ Z ∧ w ∈ Z ∧ moveRel (J : Set G) z w) := by
        funext z w
        rfl
      refine ⟨hFin.toFinset,(ncard_eq_toFinset_card _ hFin) ▸ hCard,?_⟩
      intro y hxy
      exact hFin.mem_toFinset.mpr ⟨D.comp_end hxy, hGraph ▸ hxy.2⟩
    · exact ⟨∅,by simp,fun y hxy => (hx (D.comp_start hxy)).elim⟩

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverRepair -/
section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace MetabelianHyperfinite

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]

/-- Inside a bounded stabilizer piece, products of two test labels whose
projection fixes the point admit a common finite horizontal alphabet. -/
theorem QuotientStages.exists_finite_repair (Q : QuotientStages G A)
    (L : ProperIntegerLength G) (m : ℕ) (P : {K : Subgroup (G ⧸ A) // K ≤ Q.stage m})
    (S : Finset G) (Y : Set X) (b : ℕ)
    (hP : ∀ y ∈ Y, Q.projectedStabilizer m y = P)
    (hB : ∀ y ∈ Y, Q.stabilizerHeight L m y ≤ b) :
    ∃ R : Finset G, (R : Set G) ⊆ A ∧
      ∀ s ∈ S, ∀ t ∈ S, QuotientGroup.mk' A (s * t) ∈ P.val →
        ∀ y ∈ Y, moveRel (R : Set G) y ((s * t) • y) := by
  classical
  let B := (L.finite_ball b).toFinset
  let π := QuotientGroup.mk' A
  let I := ↥(S : Set G) × ↥(S : Set G) × ↥(B.powerset : Set (Finset G))
  let d (i : I) : G := i.1.val * i.2.1.val
  let H (i : I) : Subgroup G := Subgroup.closure (i.2.2.val : Set G)
  let w (i : I) : G := if h : π (d i) ∈ (H i).map π then Classical.choose h else 1
  let r (i : I) : G := d i * (w i)⁻¹
  let R₀ : Set G := Set.range r ∩ A
  have hR₀ : R₀.Finite := (finite_range r).inter_of_left _
  let R := hR₀.toFinset
  refine ⟨R, fun g hg => ((hR₀.mem_toFinset.mp hg : g ∈ R₀)).2, ?_⟩
  intro s hs t ht hst y hy
  obtain ⟨u, hu, hU⟩ := Q.witness_at_stabilizerHeight L m y
  rw [hP y hy] at hu
  let T := u.toFinset
  have hT₀ : T ∈ B.powerset := by
    apply Finset.mem_powerset.mpr
    intro g hg
    exact (L.finite_ball b).mem_toFinset.mpr
      ((hU g (List.mem_toFinset.mp hg)).2.2.trans (hB y hy))
  let i : I := ⟨⟨s, hs⟩, ⟨t, ht⟩, ⟨T, hT₀⟩⟩
  have hImg : π '' (T : Set G) = {q | q ∈ Q.generators m P} := by
    ext q
    rw [← hu]
    simp only [mem_image, Finset.mem_coe, mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨g, hg, he⟩ => ⟨g, List.mem_toFinset.mp hg, he⟩,
      fun ⟨g, hg, he⟩ => ⟨g, List.mem_toFinset.mpr hg, he⟩⟩
  have hp : π (d i) ∈ (H i).map π := by
    change π (s * t) ∈ (Subgroup.closure (T : Set G)).map π
    rw [MonoidHom.map_closure, hImg, Q.generate]
    exact hst
  have hw : w i ∈ H i ∧ π (w i) = π (d i) := by
    have he : w i = Classical.choose hp := dif_pos hp
    rw [he]
    exact ⟨(Classical.choose_spec hp).1, (Classical.choose_spec hp).2⟩
  have hWFix : w i • y = y := by
    have hLe : H i ≤ MulAction.stabilizer G y := (Subgroup.closure_le _).mpr
      (fun g hg => MulAction.mem_stabilizer_iff.mpr (hU g (List.mem_toFinset.mp hg)).2.1)
    exact MulAction.mem_stabilizer_iff.mp (hLe hw.1)
  have hRA : r i ∈ A := by
    apply (QuotientGroup.eq_one_iff (r i)).mp
    change π (d i * (w i)⁻¹) = 1
    rw [map_mul, map_inv, hw.2, mul_inv_cancel]
  have hInvFix : (w i)⁻¹ • y = y := by
    have he := congrArg (fun z : X => (w i)⁻¹ • z) hWFix
    rwa [inv_smul_smul, eq_comm] at he
  refine ⟨r i, hR₀.mem_toFinset.mpr ⟨⟨i, rfl⟩, hRA⟩, ?_⟩
  change (d i * (w i)⁻¹) • y = d i • y
  rw [mul_smul, hInvFix]

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoreControl -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite
open Set
open scoped Pointwise

namespace Controlled

variable {G : Type*} [Group G] {A H H' : Subgroup G} {C D : Set G}

theorem mono (hC : Controlled A H C) (hDC : D ⊆ C) : Controlled A H D := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  exact ⟨K,hKA,hK,F,hF,hFH,hDC.trans hCF⟩

theorem mono_ambient (hC : Controlled A H C) (hHH' : H ≤ H') : Controlled A H' C := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  exact ⟨K,hKA,hK,F,hF,hFH.trans hHH',hCF⟩

theorem of_finite (hC : C.Finite) (hCH : C ⊆ (H : Set G)) : Controlled A H C := by
  refine ⟨⊥,bot_le,Subgroup.FG.bot,C,hC,hCH,?_⟩
  intro x hx
  exact ⟨1,Subgroup.one_mem _,x,hx,one_mul _⟩

theorem subset_ambient (hC : Controlled A H C) (hAH : A ≤ H) : C ⊆ (H : Set G) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  intro x hx
  obtain ⟨k,hk,f,hf,rfl⟩ := hCF hx
  exact H.mul_mem (hAH (hKA hk)) (hFH hf)

theorem inter_ambient (hC : Controlled A H C) (hAH' : A ≤ H') :
    Controlled A H' (C ∩ (H' : Set G)) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  refine ⟨K,hKA,hK,F ∩ (H' : Set G),hF.inter_of_left _,inter_subset_right,?_⟩
  rintro x ⟨hx,hxH⟩
  obtain ⟨k,hk,f,hf,rfl⟩ := hCF hx
  have hff := H'.mul_mem (H'.inv_mem (hAH' (hKA hk))) hxH
  exact ⟨k,hk,f,⟨hf,by change f ∈ H'; simpa only [inv_mul_cancel_left] using hff⟩,rfl⟩

theorem union (hC : Controlled A H C) (hD : Controlled A H D) :
    Controlled A H (C ∪ D) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  obtain ⟨J,hJA,hJ,T,hT,hTH,hDT⟩ := hD
  refine ⟨K ⊔ J,sup_le hKA hJA,hK.sup hJ,F ∪ T,hF.union hT,union_subset hFH hTH,?_⟩
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨k,hk,f,hf,rfl⟩ := hCF hx
    exact ⟨k,(show K ≤ K ⊔ J from le_sup_left) hk,f,Or.inl hf,rfl⟩
  · obtain ⟨j,hj,t,ht,rfl⟩ := hDT hx
    exact ⟨j,(show J ≤ K ⊔ J from le_sup_right) hj,t,Or.inr ht,rfl⟩

private theorem flat_MetabelianProof_CoreControl_fg_map {K : Subgroup G} (hK : K.FG) (ρ : G →* G) : (K.map ρ).FG := by
  classical
  obtain ⟨T,hT⟩ := hK
  exact ⟨T.image ρ, by rw [← hT, ρ.map_closure, Finset.coe_image]⟩

variable [A.Normal]

private theorem flat_MetabelianProof_CoreControl_conjugated_fg_subgroup {K : Subgroup G} (F : Set G) (hF : F.Finite)
    (hKA : K ≤ A) (hK : K.FG) :
    ∃ J : Subgroup G, J ≤ A ∧ J.FG ∧
      ∀ f ∈ F, ∀ k ∈ K, f*k*f⁻¹ ∈ J := by
  let conj := fun f : G => K.map (MulAut.conj f).toMonoidHom
  let J := ⨆ f ∈ F, conj f
  have hA : ∀ f, conj f ≤ A := by
    rintro f _ ⟨k,hk,rfl⟩
    exact (inferInstance : A.Normal).conj_mem k (hKA hk) f
  refine ⟨J,iSup_le fun f => iSup_le fun _ => hA f,
    Subgroup.FG.biSup hF conj (fun f _ => flat_MetabelianProof_CoreControl_fg_map hK (MulAut.conj f).toMonoidHom),?_⟩
  intro f hf k hk
  have hle : conj f ≤ J := (le_iSup (fun _ : f ∈ F => conj f) hf).trans
    (le_iSup (fun t => ⨆ _ : t ∈ F, conj t) f)
  exact hle ⟨k,hk,rfl⟩

theorem mul (hC : Controlled A H C) (hD : Controlled A H D) :
    Controlled A H (C*D) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  obtain ⟨J,hJA,hJ,T,hT,hTH,hDT⟩ := hD
  obtain ⟨U,hUA,hU,hFU⟩ := flat_MetabelianProof_CoreControl_conjugated_fg_subgroup F hF hJA hJ
  refine ⟨K ⊔ U,sup_le hKA hUA,hK.sup hU,F*T,hF.mul hT,?_,?_⟩
  · rintro x ⟨f,hf,t,ht,rfl⟩
    exact H.mul_mem (hFH hf) (hTH ht)
  · rintro x ⟨a,ha,b,hb,rfl⟩
    obtain ⟨k,hk,f,hf,rfl⟩ := hCF ha
    obtain ⟨j,hj,t,ht,rfl⟩ := hDT hb
    refine ⟨k*(f*j*f⁻¹), (K ⊔ U).mul_mem
       ((show K ≤ K ⊔ U from le_sup_left) hk) ((show U ≤ K ⊔ U from le_sup_right) (hFU f hf j hj)),
      f*t, Set.mul_mem_mul hf ht,?_⟩
    simp [mul_assoc]

theorem inv (hC : Controlled A H C) : Controlled A H C⁻¹ := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  obtain ⟨J,hJA,hJ,hFJ⟩ := flat_MetabelianProof_CoreControl_conjugated_fg_subgroup F⁻¹ hF.inv hKA hK
  refine ⟨J,hJA,hJ,F⁻¹,hF.inv,fun f hf => ?_,?_⟩
  · change f ∈ H
    simpa only [inv_inv] using H.inv_mem (hFH hf)
  intro x hx
  obtain ⟨k,hk,f,hf,he⟩ := hCF hx
  have hfg : f⁻¹ ∈ F⁻¹ := by simpa using hf
  refine ⟨f⁻¹*k⁻¹*(f⁻¹)⁻¹,hFJ _ hfg _ (K.inv_mem hk),f⁻¹,hfg,?_⟩
  simpa [mul_assoc] using congrArg Inv.inv he

end Controlled

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverBands -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

/-- Height cutoffs leaving a gap between different bands of the same parity. -/
def bandCutoff (p s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => bandCutoff p s i + 2 * max (p (bandCutoff p s i)) (s (bandCutoff p s i)) + 1

namespace HeightBands

variable (p s : ℕ → ℕ)

theorem cutoff_strictMono : StrictMono (bandCutoff p s) :=
  strictMono_nat_of_lt_succ fun i => by rw [bandCutoff]; omega

theorem le_cutoff (i : ℕ) : i ≤ bandCutoff p s i := by
  induction i with
  | zero => simp [bandCutoff]
  | succ i hi => rw [bandCutoff]; omega

private theorem flat_MetabelianProof_CoverBands_exists_cutoff (t : ℕ) : ∃ i, t < bandCutoff p s (i+1) :=
  ⟨t,(Nat.lt_succ_self _).trans_le (le_cutoff p s _)⟩

noncomputable def index (t : ℕ) : ℕ := by
  classical
  exact Nat.find (flat_MetabelianProof_CoverBands_exists_cutoff p s t)

theorem index_lt (t : ℕ) : t < bandCutoff p s (index p s t + 1) := by
  classical
  exact Nat.find_spec (flat_MetabelianProof_CoverBands_exists_cutoff p s t)

theorem cutoff_le_index (t : ℕ) : bandCutoff p s (index p s t) ≤ t := by
  classical
  cases hi : index p s t with
  | zero => simp [bandCutoff]
  | succ j =>
    exact Nat.le_of_not_gt (Nat.find_min (flat_MetabelianProof_CoverBands_exists_cutoff p s t) (by
      change j < index p s t
      omega))

theorem index_le (t : ℕ) : index p s t ≤ t :=
  (le_cutoff p s _).trans (cutoff_le_index p s t)

theorem index_eq_iff (t i : ℕ) :
    index p s t = i ↔ bandCutoff p s i ≤ t ∧ t < bandCutoff p s (i+1) := by
  constructor
  · rintro rfl
    exact ⟨cutoff_le_index p s t,index_lt p s t⟩
  · rintro ⟨hL,hU⟩
    rcases lt_trichotomy (index p s t) i with h | h | h
    · exact ((index_lt p s t).not_ge ((cutoff_strictMono p s).monotone h |>.trans hL)).elim
    · exact h
    · exact (hU.not_ge ((cutoff_strictMono p s).monotone h |>.trans (cutoff_le_index p s t))).elim

theorem gap (h : ℕ → ℕ → Prop) (hh : ∀ ⦃u v⦄, h u v → h v u)
    (hmove : ∀ ⦃u v⦄, h u v → v ≤ u + 2*max (p u) (s u))
    (hp : Monotone p) (hs : Monotone s) {u v : ℕ} (huv : h u v)
    (hPar : index p s u % 2 = index p s v % 2) : index p s u = index p s v := by
  have advance {a b : ℕ} (hab : h a b) : index p s b ≤ index p s a + 1 := by
    have hle := (index_lt p s a).le
    have hb := hmove hab
    have hb' := Nat.mul_le_mul_left 2 (max_le_max (hp hle) (hs hle))
    have ht : b < bandCutoff p s (index p s a + 1 + 1) := by rw [bandCutoff]; omega
    by_contra! hn
    exact ht.not_ge (((cutoff_strictMono p s).monotone hn).trans (cutoff_le_index p s b))
  have h₁ := advance huv
  have h₂ := advance (hh huv)
  omega

variable {X : Type*} [MeasurableSpace X]

theorem measurable_index {h : X → ℕ} (hh : Measurable h) :
    Measurable (fun x => index p s (h x)) :=
  (measurable_of_countable (index p s)).comp hh

end HeightBands

namespace CellFamily

variable {G X I : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [Countable I]

/-- Take the disjoint union of a countable collection of partial partitions. -/
def stack (F : I → CellFamily G X) (hDis : ∀ ⦃i j⦄, ((F i).support ∩ (F j).support).Nonempty → i = j) :
    CellFamily G X where
  support := ⋃ i, (F i).support
  rel := fun x y => ∃ i, (F i).rel x y
  measurable_support := MeasurableSet.iUnion fun i => (F i).measurable_support
  measurable_rel := BorelRel.iUnion fun i => (F i).measurable_rel
  endpoints_mem := by
    rintro x y ⟨i,hxy⟩
    obtain ⟨hx,hy⟩ := (F i).endpoints_mem hxy
    exact ⟨mem_iUnion.mpr ⟨i,hx⟩,mem_iUnion.mpr ⟨i,hy⟩⟩
  refl := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨i,(F i).refl hi⟩
  symm := by rintro x y ⟨i,hxy⟩; exact ⟨i,(F i).symm hxy⟩
  trans := by
    rintro x y z ⟨i,hxy⟩ ⟨j,hyz⟩
    obtain rfl : i = j := hDis ⟨y,(F i).endpoints_mem hxy |>.2,(F j).endpoints_mem hyz |>.1⟩
    exact ⟨i,(F i).trans hxy hyz⟩
  finite_class := by
    classical
    intro x
    by_cases hx : ∃ i, x ∈ (F i).support
    · obtain ⟨i,hi⟩ := hx
      refine ((F i).finite_class x).subset ?_
      rintro y ⟨j,hxy⟩
      obtain rfl : j = i := hDis ⟨x,(F j).endpoints_mem hxy |>.1,hi⟩
      exact hxy
    · apply finite_empty.subset
      rintro y ⟨i,hxy⟩
      exact (hx ⟨i,(F i).endpoints_mem hxy |>.1⟩).elim
  within_orbit := by rintro x y ⟨i,hxy⟩; exact (F i).within_orbit hxy

def empty : CellFamily G X where
  support := ∅
  rel := fun _ _ => False
  measurable_support := MeasurableSet.empty
  measurable_rel := MeasurableSet.empty
  endpoints_mem := by intro _ _ h; exact h.elim
  refl := by intro _ h; exact h.elim
  symm := by intro _ _ h; exact h.elim
  trans := by intro _ _ _ h; exact h.elim
  finite_class := fun _ => finite_empty
  within_orbit := by intro _ _ h; exact h.elim

theorem separated_stack {T : X → X → Prop} (F : I → CellFamily G X)
    (hDis : ∀ ⦃i j⦄, ((F i).support ∩ (F j).support).Nonempty → i = j)
    (hNoCross : ∀ ⦃i j x y⦄, x ∈ (F i).support → y ∈ (F j).support → T x y → i = j)
    (hSep : ∀ i, (F i).Separated T) : (stack F hDis).Separated T := by
  intro x y hx hy hxy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  obtain rfl : i = j := hNoCross hi hj hxy
  exact ⟨i,hSep i hi hj hxy⟩

/-- Each endpoint's height bounds the two natural-number indices of its piece.
A finite maximum then controls labels in the union. -/
theorem boundedLabels_stack (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (F : ℕ × ℕ → CellFamily G X)
    (hDis : ∀ ⦃i j⦄, ((F i).support ∩ (F j).support).Nonempty → i = j)
    (hIndex : ∀ i x, x ∈ (F i).support → max i.1 i.2 ≤ h x)
    (hL : ∀ i, HasBoundedLabels L h C (F i).rel) : HasBoundedLabels L h C (stack F hDis).rel := by
  classical
  choose b hb hLabels using hL
  let B (t : ℕ) := ((Finset.range (t+1)).product (Finset.range (t+1))).sup (fun i => b i t)
  have hB (i : ℕ × ℕ) (t : ℕ) (hi : max i.1 i.2 ≤ t) : b i t ≤ B t := by
    apply Finset.le_sup (f := fun i => b i t)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hi)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans hi))⟩
  refine ⟨B, ?_, ?_⟩
  · intro u v huv
    apply Finset.sup_le
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hi
    exact (hb i huv).trans (hB i v ((max_le (Nat.le_of_lt_succ (Finset.mem_range.mp h₁))
      (Nat.le_of_lt_succ (Finset.mem_range.mp h₂))).trans huv))
  · rintro x y ⟨i,hxy⟩
    obtain ⟨hx,hy⟩ := (F i).endpoints_mem hxy
    obtain ⟨⟨g,hg,hgx,hgL⟩,⟨f,hf,hfy,hfL⟩⟩ := hLabels i hxy
    exact ⟨⟨g,hg,hgx,hgL.trans (hB i _ (hIndex i x hx))⟩,
      ⟨f,hf,hfy,hfL.trans (hB i _ (hIndex i y hy))⟩⟩

end CellFamily
end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverStatement -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- The two separation tests can be chosen after the two output bounds. The
first family count is fixed for a quotient stage. -/
def StageCoverBound (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    (A : Subgroup G) [A.Normal] (Q : QuotientStages G A)
    (L : ProperIntegerLength G) (firstCount : ℕ → ℕ) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → n ≤ m → ∀ C W : Set G,
    Controlled A (Q.ambient n) C → Controlled A (Q.ambient n) W →
    ∃ C' : Set G, Controlled A (Q.ambient n) C' ∧
      ∃ k : ℕ, 1 ≤ k ∧
        ∀ (P S : X → X → Prop) (U : Set X),
          IsTest (G := G) P → IsTest (G := G) S → MeasurableSet U →
          HasBoundedLabels L (Q.height L m) C P →
          HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) S →
          (∃ b : ℕ → ℕ, Monotone b ∧ ∀ x ∈ U,
            Q.code n (Q.projectedStabilizer n x) ≤ m ∧
            Q.HasWitness L n W x (b (Q.height L m x))) →
          ∃ (first : Fin (firstCount n) → CellFamily G X)
            (auxiliary : Fin k → CellFamily G X),
            (∀ i, (first i).support ⊆ U ∧ (first i).Separated P ∧
              HasBoundedLabels L (Q.height L m) C' (first i).rel) ∧
            (∀ j, (auxiliary j).support ⊆ U ∧ (auxiliary j).Separated S ∧
              HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) (auxiliary j).rel) ∧
            ∀ x ∈ U, (∃ i, x ∈ (first i).support) ∨ ∃ j, x ∈ (auxiliary j).support

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverGlobal -/
section

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace MetabelianHyperfinite

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- The fixed-data part of the cover construction, restricted to a single
bounded-height piece with specified stabilizers. -/
def StagePieceCover (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (P : {H : Subgroup (G ⧸ A) // H ≤ Q.stage n})
    (C W C' : Set G) (d k : ℕ) : Prop :=
  ∀ (a₀ : ℕ) (F S₀ : Finset G) (U : Set X) (Pm : {H : Subgroup (G ⧸ A) // H ≤ Q.stage m}),
    (∀ g ∈ F, g⁻¹ ∈ F) → (∀ g ∈ S₀, g⁻¹ ∈ S₀) → 1 ∈ F → 1 ∈ S₀ →
    (∀ g ∈ F, g ∈ C ∧ L.len g ≤ a₀) → (S₀ : Set G) ⊆ Q.ambient m →
    MeasurableSet U →
    (∀ x ∈ U, Q.projectedStabilizer n x = P ∧ Q.projectedStabilizer m x = Pm ∧
      Q.height L m x ≤ a₀ ∧ Q.HasWitness L n W x a₀) →
    ∃ (first : Fin (d + 1) → CellFamily G X) (auxiliary : Fin k → CellFamily G X),
      (∀ i, (first i).support ⊆ U ∧ (first i).Separated (moveRel (F : Set G)) ∧
        HasBoundedLabels L (Q.height L m) C' (first i).rel) ∧
      (∀ j, (auxiliary j).support ⊆ U ∧ (auxiliary j).Separated (moveRel (S₀ : Set G)) ∧
        HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) (auxiliary j).rel) ∧
      ∀ x ∈ U, (∃ i, x ∈ (first i).support) ∨ ∃ j, x ∈ (auxiliary j).support

/-- A bounded-height piece, with a uniform number of auxiliary rows after padding. -/
structure PieceResult (L : ProperIntegerLength G) (h : X → ℕ) (C D : Set G)
    (P S : X → X → Prop) (U : Set X) (d k : ℕ) where
  first : Fin d → CellFamily G X
  auxiliary : Fin k → CellFamily G X
  first_spec : ∀ i, (first i).support ⊆ U ∧ (first i).Separated P ∧
    HasBoundedLabels L h C (first i).rel
  auxiliary_spec : ∀ i, (auxiliary i).support ⊆ U ∧ (auxiliary i).Separated S ∧
    HasBoundedLabels L h D (auxiliary i).rel
  coverage : ∀ x ∈ U, (∃ i, x ∈ (first i).support) ∨ ∃ j, x ∈ (auxiliary j).support

private theorem flat_MetabelianProof_CoverGlobal_empty_spec (L : ProperIntegerLength G) (h : X → ℕ)
    (C : Set G) (P : X → X → Prop) (U : Set X) :
    (CellFamily.empty (G := G) (X := X)).support ⊆ U ∧
      (CellFamily.empty (G := G) (X := X)).Separated P ∧
      HasBoundedLabels L h C (CellFamily.empty (G := G) (X := X)).rel :=
  ⟨empty_subset _, fun _ _ hx => hx.elim, id, monotone_id, fun _ _ hf => hf.elim⟩

private theorem flat_MetabelianProof_CoverGlobal_controlled_iUnion_finite {I : Type*} [Fintype I] {H : Subgroup G}
    (F : I → Set G) (hF : ∀ i, Controlled A H (F i)) : Controlled A H (⋃ i, F i) := by
  classical
  have hU (J : Finset I) : Controlled A H (⋃ i ∈ J, F i) := by
    induction J using Finset.induction_on with
    | empty => simpa using (Controlled.of_finite (A := A) (H := H)
        (Set.finite_empty : (∅ : Set G).Finite) (empty_subset (H : Set G)))
    | insert i J hJ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hF i).union ih
  simpa using hU Finset.univ

private theorem flat_MetabelianProof_CoverGlobal_projectedStabilizer_eq_of_stage {Q : QuotientStages G A} {n m : ℕ}
    (hnm : n ≤ m) {x y : X}
    (h : Q.projectedStabilizer m x = Q.projectedStabilizer m y) :
    Q.projectedStabilizer n x = Q.projectedStabilizer n y := by
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change Q.stage m ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) =
    Q.stage m ⊓ (MulAction.stabilizer G y).map (QuotientGroup.mk' A) at h'
  change Q.stage n ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) =
    Q.stage n ⊓ (MulAction.stabilizer G y).map (QuotientGroup.mk' A)
  rw [← inf_eq_left.mpr (Q.increasing hnm), inf_assoc, h', ← inf_assoc,
    inf_eq_left.mpr (Q.increasing hnm)]

private theorem flat_MetabelianProof_CoverGlobal_projectedStabilizer_eq_of_orbit (Q : QuotientStages G A) (m : ℕ)
    {x y : X} (h : (MulAction.orbitRel G X).r x y) :
    Q.projectedStabilizer m x = Q.projectedStabilizer m y := by
  obtain ⟨g, _, rfl⟩ := (orbitRel_iff_move x y).mp h
  exact (Q.projectedStabilizer_smul' m x g).symm

private theorem flat_MetabelianProof_CoverGlobal_mergeByParity (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (T : X → X → Prop) (U : Set X) (band code : X → ℕ) (q : ℕ)
    (F : ℕ × ℕ → Fin q → CellFamily G X)
    (hF : ∀ ij a, (F ij a).support ⊆ {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2} ∧
      (F ij a).Separated T ∧ HasBoundedLabels L h C (F ij a).rel)
    (hIndex : ∀ x ∈ U, max (band x) (code x) ≤ h x)
    (hGap : ∀ ⦃x y⦄, T x y → band x % 2 = band y % 2 → band x = band y ∧ code x = code y) :
    ∃ FF : Fin (q + q) → CellFamily G X,
      (∀ i, (FF i).support ⊆ U ∧ (FF i).Separated T ∧ HasBoundedLabels L h C (FF i).rel) ∧
      ∀ x, (∃ ij a, x ∈ (F ij a).support) → ∃ a, x ∈ (FF a).support := by
  classical
  let layer (p : ℕ) (a : Fin q) (ij : ℕ × ℕ) : CellFamily G X :=
    if ij.1 % 2 = p then F ij a else CellFamily.empty
  have hLayer (p : ℕ) (a : Fin q) (ij : ℕ × ℕ) :
      (layer p a ij).support ⊆ {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2} ∧
      (layer p a ij).Separated T ∧ HasBoundedLabels L h C (layer p a ij).rel := by
    by_cases he : ij.1 % 2 = p
    · simpa only [layer, if_pos he] using hF ij a
    · simpa only [layer, if_neg he] using flat_MetabelianProof_CoverGlobal_empty_spec L h C T
        {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2}
  have hDis (p : ℕ) (a : Fin q) : ∀ ⦃i j⦄,
      ((layer p a i).support ∩ (layer p a j).support).Nonempty → i = j := by
    rintro i j ⟨x, hx, hy⟩
    exact Prod.ext (((hLayer p a i).1 hx).2.1.symm.trans ((hLayer p a j).1 hy).2.1)
      (((hLayer p a i).1 hx).2.2.symm.trans ((hLayer p a j).1 hy).2.2)
  have hPar (p : ℕ) (a : Fin q) (ij : ℕ × ℕ) {x : X} (hx : x ∈ (layer p a ij).support) :
      band x % 2 = p := by
    by_cases he : ij.1 % 2 = p
    · rw [((hLayer p a ij).1 hx).2.1, he]
    · simp [layer, he, CellFamily.empty] at hx
  let stack (p : ℕ) (a : Fin q) := CellFamily.stack (layer p a) (hDis p a)
  have hSpec (p : ℕ) (a : Fin q) :
      (stack p a).support ⊆ U ∧ (stack p a).Separated T ∧ HasBoundedLabels L h C (stack p a).rel := by
    refine ⟨?_, CellFamily.separated_stack (layer p a) (hDis p a) ?_
      (fun ij => (hLayer p a ij).2.1), ?_⟩
    · intro x hx
      obtain ⟨ij, hxi⟩ := mem_iUnion.mp hx
      exact ((hLayer p a ij).1 hxi).1
    · intro i j x y hx hy hxy
      obtain ⟨hb, hc⟩ := hGap hxy ((hPar p a i hx).trans (hPar p a j hy).symm)
      obtain ⟨_, hbx, hcx⟩ := (hLayer p a i).1 hx
      obtain ⟨_, hby, hcy⟩ := (hLayer p a j).1 hy
      exact Prod.ext (hbx.symm.trans (hb.trans hby)) (hcx.symm.trans (hc.trans hcy))
    · refine CellFamily.boundedLabels_stack L h C (layer p a) (hDis p a)
        (fun ij x hx => ?_) (fun ij => (hLayer p a ij).2.2)
      obtain ⟨hxu, hb, hc⟩ := (hLayer p a ij).1 hx
      simpa only [hb, hc] using hIndex x hxu
  refine ⟨Fin.addCases (stack 0) (stack 1), ?_, ?_⟩
  · intro a
    cases a using Fin.addCases with
    | left a => simpa only [Fin.addCases_left] using hSpec 0 a
    | right a => simpa only [Fin.addCases_right] using hSpec 1 a
  · rintro x ⟨ij, a, ha⟩
    have hCases : ij.1 % 2 = 0 ∨ ij.1 % 2 = 1 := by omega
    rcases hCases with he | he
    · refine ⟨a.castAdd q, ?_⟩
      have hc : x ∈ (stack 0 a).support := mem_iUnion.mpr ⟨ij, by simpa only [layer, if_pos he] using ha⟩
      simpa only [Fin.addCases_left] using hc
    · refine ⟨a.natAdd q, ?_⟩
      have hc : x ∈ (stack 1 a).support := mem_iUnion.mpr ⟨ij, by simpa only [layer, if_pos he] using ha⟩
      simpa only [Fin.addCases_right] using hc

private noncomputable def flat_MetabelianProof_CoverGlobal_finiteLabels (L : ProperIntegerLength G) (C : Set G) (a : ℕ) : Finset G :=
  ((L.finite_ball a).inter_of_right C).toFinset

private theorem flat_MetabelianProof_CoverGlobal_mem_finiteLabels (L : ProperIntegerLength G) (C : Set G) (a : ℕ) (g : G) :
    g ∈ flat_MetabelianProof_CoverGlobal_finiteLabels L C a ↔ g ∈ C ∧ L.len g ≤ a := by
  classical
  exact Set.Finite.mem_toFinset _

private theorem flat_MetabelianProof_CoverGlobal_finiteLabels_inv (L : ProperIntegerLength G) (C : Set G) (a : ℕ)
    (hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C) :
    ∀ g ∈ flat_MetabelianProof_CoverGlobal_finiteLabels L C a, g⁻¹ ∈ flat_MetabelianProof_CoverGlobal_finiteLabels L C a := by
  intro g hg
  obtain ⟨hgC, hgL⟩ := (flat_MetabelianProof_CoverGlobal_mem_finiteLabels L C a g).mp hg
  exact (flat_MetabelianProof_CoverGlobal_mem_finiteLabels L C a g⁻¹).mpr ⟨hC hgC, by rwa [L.len_inv]⟩

/-- Uniform fixed-piece bounds imply the full two-scale cover, by alternating
height bands and splitting each band by its projected stabilizer. -/
theorem stageCoverBound_of_pieces (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (d : ℕ → ℕ)
    (piece : ∀ n m, 1 ≤ n → n ≤ m → ∀ C W : Set G,
      Controlled A (Q.ambient n) C → Controlled A (Q.ambient n) W →
      1 ∈ C → (∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C) →
      ∀ P : {H : Subgroup (G ⧸ A) // H ≤ Q.stage n}, Q.code n P ≤ m →
      ∃ (C' : Set G) (k : ℕ), Controlled A (Q.ambient n) C' ∧ 0 < k ∧
        StagePieceCover (X := X) Q L n m P C W C' (d n) k) :
    StageCoverBound G X A Q L (fun n => 2 * (d n + 1)) := by
  classical
  intro n m hn hnm C W hC hW
  let D : Set G := {1} ∪ (C ∪ C⁻¹)
  have hD : Controlled A (Q.ambient n) D :=
    (Controlled.of_finite (finite_singleton _) (singleton_subset_iff.mpr (Q.ambient n).one_mem)).union
      (hC.union hC.inv)
  have hDC : C ⊆ D := fun g hg => Or.inr (Or.inl hg)
  have hD₁ : 1 ∈ D := Or.inl (mem_singleton _)
  have hDinv : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D := by
    intro g hg
    rcases hg with hg | hg | hg
    · left
      simpa only [mem_singleton_iff, inv_eq_one] using hg
    · exact Or.inr (Or.inr (by simpa only [Set.mem_inv, inv_inv] using hg))
    · exact Or.inr (Or.inl hg)
  let I := {P : {H : Subgroup (G ⧸ A) // H ≤ Q.stage n} // Q.code n P ≤ m}
  let codeI (P : I) : Fin (m + 1) := ⟨Q.code n P.val, Nat.lt_succ_of_le P.property⟩
  have hCodeI : Function.Injective codeI := fun a b eq =>
    Subtype.ext ((Q.injectiveCode n) (congrArg Fin.val eq))
  letI : Fintype I := Fintype.ofInjective codeI hCodeI
  have hPiece (P : I) : ∃ (C' : Set G) (k : ℕ), Controlled A (Q.ambient n) C' ∧ 0 < k ∧
      StagePieceCover (X := X) Q L n m P.val D W C' (d n) k :=
    piece n m hn hnm D W hD hW hD₁ hDinv P.val P.property
  choose C' k hC' hk hPlan using hPiece
  let C₁ := ⋃ P, C' P
  let K := max 1 (Finset.univ.sup k)
  have hK (P : I) : k P ≤ K := (Finset.le_sup (f := k) (Finset.mem_univ P)).trans (le_max_right _ _)
  refine ⟨C₁, flat_MetabelianProof_CoverGlobal_controlled_iUnion_finite C' hC', K + K, by
    have : 1 ≤ K := le_max_left _ _
    omega, ?_⟩
  intro P S U hP hS hU hPL hSL hUL
  obtain ⟨p, hp, hPLabel⟩ := hPL
  obtain ⟨s, hs, hSLabel⟩ := hSL
  obtain ⟨w, hw, hWLabel⟩ := hUL
  let h := Q.height L m (X := X)
  let band (x : X) := HeightBands.index p s (h x)
  let code (x : X) := Q.code m (Q.projectedStabilizer m x)
  let U₀ (ij : ℕ × ℕ) := {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2}
  have hHeight : Measurable h := Q.measurable_height L m
  have hBand : Measurable band := HeightBands.measurable_index p s hHeight
  have hCode : Measurable code := Q.measurable_code m
  have hU₀ (ij : ℕ × ℕ) : MeasurableSet (U₀ ij) :=
    hU.inter (((measurableSet_singleton ij.1).preimage hBand).inter
      ((measurableSet_singleton ij.2).preimage hCode))
  have hIndex (x : X) (_ : x ∈ U) : max (band x) (code x) ≤ h x :=
    max_le (HeightBands.index_le p s (h x))
      ((Q.stabilizerHeight_code_le L m x).trans (Q.stabilizerHeight_le_height L
        (hn.trans hnm) le_rfl x))
  let T (u v : ℕ) := ∃ x y, h x = u ∧ h y = v ∧ (P x y ∨ S x y)
  have hTs : ∀ ⦃u v⦄, T u v → T v u := by
    rintro u v ⟨x, y, hx, hy, hxy | hxy⟩
    · exact ⟨y, x, hy, hx, Or.inl (hP.2.1 hxy)⟩
    · exact ⟨y, x, hy, hx, Or.inr (hS.2.1 hxy)⟩
  have hTm : ∀ ⦃u v⦄, T u v → v ≤ u + 2 * max (p u) (s u) := by
    rintro u v ⟨x, y, rfl, rfl, hxy | hxy⟩
    · obtain ⟨g, _, rfl, hg⟩ := (hPLabel hxy).1
      exact (Q.height_regular L m g x).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hg.trans (le_max_left _ _))) _)
    · obtain ⟨g, _, rfl, hg⟩ := (hSLabel hxy).1
      exact (Q.height_regular L m g x).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hg.trans (le_max_right _ _))) _)
  have hGap {x y : X} (hxy : P x y ∨ S x y) (he : band x % 2 = band y % 2) :
      band x = band y ∧ code x = code y := by
    refine ⟨HeightBands.gap p s T hTs hTm hp hs ⟨x, y, rfl, rfl, hxy⟩ he, ?_⟩
    have hOrbit : (MulAction.orbitRel G X).r x y :=
      hxy.elim (fun hp => hP.2.2.2 hp) (fun hs => hS.2.2.2 hs)
    exact congrArg (Q.code m) (flat_MetabelianProof_CoverGlobal_projectedStabilizer_eq_of_orbit Q m hOrbit)
  have hLocal (ij : ℕ × ℕ) :
      Nonempty (PieceResult L h C₁ (Q.ambient m : Set G) P S (U₀ ij) (d n + 1) K) := by
    by_cases hNon : (U₀ ij).Nonempty
    · obtain ⟨z, hz⟩ := hNon
      let Pn : I := ⟨Q.projectedStabilizer n z, (hWLabel z hz.1).1⟩
      let Pm := Q.projectedStabilizer m z
      let upper := bandCutoff p s (ij.1 + 1)
      let a := max upper (max (p upper) (max (s upper) (w upper)))
      let F := flat_MetabelianProof_CoverGlobal_finiteLabels L D a
      let S₀ := flat_MetabelianProof_CoverGlobal_finiteLabels L (Q.ambient m : Set G) a
      have hUp {x : X} (hx : x ∈ U₀ ij) : h x ≤ upper :=
        ((HeightBands.index_eq_iff p s (h x) ij.1).mp hx.2.1).2.le
      have hA₁ : upper ≤ a := le_max_left _ _
      have hA₂ : p upper ≤ a := (le_max_left _ _).trans (le_max_right _ _)
      have hA₃ : s upper ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hA₄ : w upper ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hPm {x : X} (hx : x ∈ U₀ ij) : Q.projectedStabilizer m x = Pm :=
        Q.injectiveCode m (hx.2.2.trans hz.2.2.symm)
      have hInputs (x : X) (hx : x ∈ U₀ ij) :
          Q.projectedStabilizer n x = Pn.val ∧ Q.projectedStabilizer m x = Pm ∧
          h x ≤ a ∧ Q.HasWitness L n W x a := by
        obtain ⟨l, hl, hwl⟩ := (hWLabel x hx.1).2
        exact ⟨flat_MetabelianProof_CoverGlobal_projectedStabilizer_eq_of_stage hnm (hPm hx), hPm hx, (hUp hx).trans hA₁,
          l, hl, fun g hg => ⟨(hwl g hg).1, (hwl g hg).2.1,
            (hwl g hg).2.2.trans ((hw (hUp hx)).trans hA₄)⟩⟩
      have hFirstMoves {x y : X} (hx : x ∈ U₀ ij) (hxy : P x y) : moveRel (F : Set G) x y := by
        obtain ⟨g, hg, hxy, hgL⟩ := (hPLabel hxy).1
        exact ⟨g, (flat_MetabelianProof_CoverGlobal_mem_finiteLabels L D a g).mpr ⟨hDC hg, hgL.trans ((hp (hUp hx)).trans hA₂)⟩, hxy⟩
      have hAuxMoves {x y : X} (hx : x ∈ U₀ ij) (hxy : S x y) : moveRel (S₀ : Set G) x y := by
        obtain ⟨g, hg, hxy, hgL⟩ := (hSLabel hxy).1
        exact ⟨g, (flat_MetabelianProof_CoverGlobal_mem_finiteLabels L (Q.ambient m : Set G) a g).mpr
          ⟨hg, hgL.trans ((hs (hUp hx)).trans hA₃)⟩, hxy⟩
      obtain ⟨Fst, Aux, hFst, hAux, hAll⟩ := hPlan Pn a F S₀ (U₀ ij) Pm
        (flat_MetabelianProof_CoverGlobal_finiteLabels_inv L D a hDinv)
        (flat_MetabelianProof_CoverGlobal_finiteLabels_inv L (Q.ambient m : Set G) a (fun _ hg => (Q.ambient m).inv_mem hg))
        ((flat_MetabelianProof_CoverGlobal_mem_finiteLabels L D a 1).mpr ⟨hD₁, by simp [L.len_one]⟩)
        ((flat_MetabelianProof_CoverGlobal_mem_finiteLabels L (Q.ambient m : Set G) a 1).mpr ⟨(Q.ambient m).one_mem, by simp [L.len_one]⟩)
        (fun g hg => (flat_MetabelianProof_CoverGlobal_mem_finiteLabels L D a g).mp hg)
        (fun g hg => ((flat_MetabelianProof_CoverGlobal_mem_finiteLabels L (Q.ambient m : Set G) a g).mp hg).1)
        (hU₀ ij) hInputs
      let aux (j : Fin K) : CellFamily G X :=
        if hj : j.val < k Pn then Aux ⟨j.val, hj⟩ else CellFamily.empty
      refine ⟨⟨Fst, aux, ?_, ?_, ?_⟩⟩
      · intro i
        obtain ⟨hi, hiS, hiL⟩ := hFst i
        exact ⟨hi, fun _ _ hx hy hxy => hiS hx hy (hFirstMoves (hi hx) hxy),
          hiL.mono_labels (subset_iUnion C' Pn)⟩
      · intro j
        by_cases hj : j.val < k Pn
        · simp only [aux, dif_pos hj]
          obtain ⟨hjU, hjS, hjL⟩ := hAux ⟨j.val, hj⟩
          exact ⟨hjU, fun _ _ hx hy hxy => hjS hx hy (hAuxMoves (hjU hx) hxy), hjL⟩
        · simpa only [aux, dif_neg hj] using flat_MetabelianProof_CoverGlobal_empty_spec L h (Q.ambient m : Set G) S (U₀ ij)
      · intro x hx
        rcases hAll x hx with hAny | ⟨j, hj⟩
        · exact Or.inl hAny
        · exact Or.inr ⟨j.castLE (hK Pn), by simpa only [aux, Fin.val_castLE, dif_pos j.isLt] using hj⟩
    · exact ⟨⟨fun _ => CellFamily.empty, fun _ => CellFamily.empty,
        fun _ => flat_MetabelianProof_CoverGlobal_empty_spec L h C₁ P (U₀ ij), fun _ => flat_MetabelianProof_CoverGlobal_empty_spec L h (Q.ambient m : Set G) S (U₀ ij),
        fun x hx => (hNon ⟨x, hx⟩).elim⟩⟩
  let localResult (ij : ℕ × ℕ) := Classical.choice (hLocal ij)
  obtain ⟨Fst, hFst, hFstCover⟩ := flat_MetabelianProof_CoverGlobal_mergeByParity L h C₁ P U band code (d n + 1)
    (fun ij => (localResult ij).first) (fun ij => (localResult ij).first_spec)
    hIndex (fun _ _ hxy => hGap (Or.inl hxy))
  obtain ⟨Aux, hAux, hAuxCover⟩ := flat_MetabelianProof_CoverGlobal_mergeByParity L h (Q.ambient m : Set G) S U band code K
    (fun ij => (localResult ij).auxiliary) (fun ij => (localResult ij).auxiliary_spec)
    hIndex (fun _ _ hxy => hGap (Or.inr hxy))
  let castSize : 2 * (d n + 1) = (d n + 1) + (d n + 1) := Nat.two_mul _
  refine ⟨fun i => Fst (i.cast castSize), Aux, fun i => hFst (i.cast castSize), hAux, ?_⟩
  intro x hx
  let ij := (band x, code x)
  rcases (localResult ij).coverage x ⟨hx, rfl, rfl⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨a, ha⟩ := hFstCover x ⟨ij, j, hj⟩
    exact Or.inl ⟨a.cast castSize.symm, by simpa using ha⟩
  · exact Or.inr (hAuxCover x ⟨ij, j, hj⟩)

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverCorrection -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set PaletteWord
open scoped Pointwise

variable {G : Type*} [Group G] {A H : Subgroup G} [A.Normal]

/-- The horizontal subgroup generated by the bounded ambient-length letters. -/
noncomputable def horizontalSubgroup (A : Subgroup G) (L : ProperIntegerLength G) (r : ℕ) :
    Subgroup G := Subgroup.closure (generators A L r : Set G)

theorem horizontalSubgroup_le (L : ProperIntegerLength G) (r : ℕ) :
    horizontalSubgroup A L r ≤ A :=
  (Subgroup.closure_le A).mpr fun g hg => ((mem_generators A L r g).mp hg).1

theorem horizontalSubgroup_mono (L : ProperIntegerLength G) {r s : ℕ} (hrs : r ≤ s) :
    horizontalSubgroup A L r ≤ horizontalSubgroup A L s :=
  Subgroup.closure_mono fun _ hg => generators_mono A L hrs hg

theorem horizontalSubgroup_fg (L : ProperIntegerLength G) (r : ℕ) :
    (horizontalSubgroup A L r).FG := ⟨generators A L r,rfl⟩

theorem horizontalSubgroup_conj (L : ProperIntegerLength G) (r : ℕ) (f : G) {a : G}
    (ha : a ∈ horizontalSubgroup A L r) :
    f*a*f⁻¹ ∈ horizontalSubgroup A L (r + 2 * L.len f) := by
  let conj := (MulAut.conj f).toMonoidHom
  have hle : horizontalSubgroup A L r ≤ (horizontalSubgroup A L (r + 2 * L.len f)).comap conj :=
    (Subgroup.closure_le _).mpr fun g hg => Subgroup.subset_closure
      (generators_conj A L r f hg)
  exact hle ha

private theorem flat_MetabelianProof_CoverCorrection_controlled_word_split (L : ProperIntegerLength G) (a b : ℕ)
    (K : Subgroup G) (hK : K ≤ horizontalSubgroup A L a) (F : Set G)
    (hF : ∀ f ∈ F, L.len f ≤ b) (w : List G) (hw : ∀ g ∈ w, g ∈ (K : Set G) * F) :
    ∃ d ∈ horizontalSubgroup A L (a + 2*b*w.length),
      ∃ f : G, L.len f ≤ b*w.length ∧ w.prod = d*f := by
  induction w with
  | nil => exact ⟨1,Subgroup.one_mem _,1,by simp [L.len_one],by simp⟩
  | cons g w ih =>
    obtain ⟨k,hk,f,hf,hg⟩ := hw g List.mem_cons_self
    obtain ⟨d,hd,t,ht,hwt⟩ := ih fun v hv => hw v (List.mem_cons_of_mem g hv)
    have hSub : a + 2*b*w.length + 2*L.len f ≤ a + 2*b*(g::w).length := by
      have ht := Nat.mul_le_mul_left 2 (hF f hf)
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    have hLen : L.len (f*t) ≤ b*(g::w).length := by
      have h := (L.len_mul f t).trans (Nat.add_le_add (hF f hf) ht)
      simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm] using h
    refine ⟨k*(f*d*f⁻¹), (horizontalSubgroup A L _).mul_mem
      (horizontalSubgroup_mono L (Nat.le_add_right _ _) (hK hk))
      (horizontalSubgroup_mono L hSub (horizontalSubgroup_conj L _ f hd)), f*t, hLen, ?_⟩
    rw [List.prod_cons,hwt,← hg]
    simp [mul_assoc]

/-- Any horizontal product of boundedly many letters in one controlled
alphabet belongs to a horizontal subgroup of linearly bounded generator radius. -/
theorem controlled_horizontal_word (L : ProperIntegerLength G) (C : Set G)
    (hC : Controlled A H C) : ∃ c : ℕ, 1 ≤ c ∧
      ∀ w : List G, (∀ g ∈ w, g ∈ C) → w.prod ∈ A →
        w.prod ∈ horizontalSubgroup A L (c*(w.length+1)) := by
  classical
  obtain ⟨K,hKA,⟨T,hT⟩,F,hF,_,hCF⟩ := hC
  let a := T.sup L.len
  let b := hF.toFinset.sup L.len
  have hK : K ≤ horizontalSubgroup A L a := by
    rw [← hT]
    apply Subgroup.closure_mono
    intro u hu
    exact (mem_generators A L a u).mpr ⟨hKA (hT ▸ Subgroup.subset_closure hu), Finset.le_sup hu⟩
  have hFlen (f : G) (hf : f ∈ F) : L.len f ≤ b :=
    Finset.le_sup (hF.mem_toFinset.mpr hf)
  refine ⟨a+2*b+1,by omega,fun w hw hA => ?_⟩
  obtain ⟨d,hd,f,hf,hde⟩ := flat_MetabelianProof_CoverCorrection_controlled_word_split L a b K hK F hFlen w
    (fun g hg => hCF (hw g hg))
  have hfa : f ∈ A := by
    have hh := A.mul_mem (A.inv_mem (horizontalSubgroup_le L _ hd)) hA
    simpa only [hde,inv_mul_cancel_left] using hh
  have hBig : a + 2*b*w.length ≤ (a+2*b+1)*(w.length+1) := by
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, one_mul]
    omega
  have hfBig : L.len f ≤ (a+2*b+1)*(w.length+1) := by
    apply hf.trans
    apply le_trans ?_ hBig
    rw [Nat.mul_assoc, two_mul]
    omega
  rw [hde]
  exact (horizontalSubgroup A L _).mul_mem (horizontalSubgroup_mono L hBig hd)
    (Subgroup.subset_closure ((mem_generators A L _ f).mpr ⟨hfa,hfBig⟩))

variable {X : Type*} [MulAction G X]

/-- A fixing word can correct the image of a comparison label in the abelian
quotient without affecting its action at the comparison's initial point. -/
theorem corrected_move (x : X) (b τ w : G) (hfix : w • x = x)
    (hπ : QuotientGroup.mk' A w = QuotientGroup.mk' A b)
    [IsMulCommutative (G ⧸ A)] :
    (b*τ*w⁻¹*τ⁻¹) ∈ A ∧ (b*τ*w⁻¹*τ⁻¹) • (τ • x) = b • (τ • x) := by
  have hi : w⁻¹ • x = x := by
    have h := congrArg (fun y : X => w⁻¹ • y) hfix.symm
    simpa only [inv_smul_smul] using h
  refine ⟨(QuotientGroup.eq_one_iff _).mp ?_,?_⟩
  · change QuotientGroup.mk' A (b*τ*w⁻¹*τ⁻¹) = 1
    simp only [map_mul,map_inv,hπ]
    rw [mul_comm' (QuotientGroup.mk' A b) (QuotientGroup.mk' A τ)]
    group
  · simp only [mul_smul,inv_smul_smul,hi]

end MetabelianHyperfinite

end

/- Source: MetabelianProof.PaletteBox -/
section

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite.PaletteBox

open scoped BigOperators

variable {I J H K : Type*} [Fintype I] [Fintype J] [CommGroup H] [CommGroup K]

def eval (a : I → H) (v : I → ℤ) : H := ∏ i, a i ^ v i

theorem eval_zero (a : I → H) : eval a 0 = 1 := by
  simp [eval]

theorem eval_add (a : I → H) (v w : I → ℤ) : eval a (v+w) = eval a v * eval a w := by
  simp only [eval,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem eval_neg (a : I → H) (v : I → ℤ) : eval a (-v) = (eval a v)⁻¹ := by
  simp only [eval,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem eval_single [DecidableEq I] (a : I → H) (i : I) : eval a (Pi.single i 1) = a i := by
  rw [eval,Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]

theorem eval_extend (a : I → H) (b : J → K) (e : I ↪ J) (f : H →* K)
    (h : ∀ i, b (e i) = f (a i)) (v : I → ℤ) :
    eval b (Function.extend e v 0) = f (eval a v) := by
  classical
  let fext := Function.extend e v 0
  change ∏ j : J, b j ^ fext j = f (∏ i : I, a i ^ v i)
  rw [map_prod]
  calc
    (∏ j : J, b j ^ fext j) = ∏ j ∈ Finset.univ.map e, b j ^ fext j := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hnot : ¬∃ i : I, e i = j := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [show fext j = 0 from Function.extend_apply' v (0 : J → ℤ) j hnot, zpow_zero]
    _ = _ := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      simp only [h, map_zpow]
      rw [show fext (e i) = v i from e.injective.extend_apply v 0 i]

def coords (I : Type*) [Fintype I] (r : ℕ) : Finset (I → ℤ) := by
  classical
  exact Fintype.piFinset fun _ : I => Finset.Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_coords {r : ℕ} {v : I → ℤ} :
    v ∈ coords I r ↔ ∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ) := by
  classical
  simp only [coords,Fintype.mem_piFinset,Finset.mem_Icc]

def box (a : I → H) (r : ℕ) : Finset H := by
  classical
  exact (coords I r).image (eval a)

@[simp] theorem mem_box {a : I → H} {r : ℕ} {h : H} :
    h ∈ box a r ↔ ∃ v : I → ℤ, (∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ)) ∧ eval a v = h := by
  classical
  simp only [box,Finset.mem_image,mem_coords]

theorem box_card (a : I → H) (r : ℕ) : (box a r).card ≤ (2*r+1) ^ Fintype.card I := by
  classical
  refine (Finset.card_image_le (s := coords I r)).trans ?_
  apply le_of_eq
  have hc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2*r+1 := by
    rw [Int.card_Icc]
    omega
  simp [coords,Fintype.card_piFinset,hc]

theorem box_one (a : I → H) (r : ℕ) : 1 ∈ box a r :=
  mem_box.mpr ⟨0,fun _ => by simp,eval_zero a⟩

theorem box_inv (a : I → H) {r : ℕ} {h : H} (hh : h ∈ box a r) : h⁻¹ ∈ box a r := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hh
  refine mem_box.mpr ⟨-v,fun i => ?_,eval_neg a v⟩
  have hi := hv i
  change -(r : ℤ) ≤ -(v i) ∧ -(v i) ≤ (r : ℤ)
  omega

theorem box_mul (a : I → H) {r s : ℕ} {h k : H}
    (hh : h ∈ box a r) (hk : k ∈ box a s) : h*k ∈ box a (r+s) := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hh
  obtain ⟨w,hw,rfl⟩ := mem_box.mp hk
  refine mem_box.mpr ⟨v+w,fun i => ?_,eval_add a v w⟩
  have hvi := hv i
  have hwi := hw i
  change -((r+s : ℕ) : ℤ) ≤ v i + w i ∧ v i + w i ≤ ((r+s : ℕ) : ℤ)
  omega

theorem box_mono (a : I → H) {r s : ℕ} (hrs : r ≤ s) : box a r ⊆ box a s := by
  intro h hh
  obtain ⟨v,hv,he⟩ := mem_box.mp hh
  exact mem_box.mpr ⟨v,fun i => by have hi := hv i; omega,he⟩

theorem box_single (a : I → H) (i : I) : a i ∈ box a 1 := by
  classical
  exact mem_box.mpr ⟨Pi.single i 1,fun j => by
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h],eval_single a i⟩

theorem box_map {a : I → H} {b : J → K} (e : I ↪ J) (f : H →* K)
    (h : ∀ i, b (e i) = f (a i)) {r : ℕ} {g : H} (hg : g ∈ box a r) :
    f g ∈ box b r := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hg
  refine mem_box.mpr ⟨Function.extend e v 0,fun j => ?_,eval_extend a b e f h v⟩
  by_cases hi : ∃ i : I, e i = j
  · obtain ⟨i,rfl⟩ := hi
    rw [e.injective.extend_apply]
    exact hv i
  · rw [Function.extend_apply' _ _ _ hi]
    simp

end MetabelianHyperfinite.PaletteBox

end

/- Source: MetabelianProof.FiniteDefectSection -/
section

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite

open scoped BigOperators
open PaletteWord

private theorem flat_MetabelianProof_FiniteDefectSection_lift_free_hom {I B Q : Type*} [Fintype I] [CommGroup B] [CommGroup Q]
    (f : B →* Q) (hf : Function.Surjective f)
    (k : Multiplicative (I → ℤ) →* Q) :
    ∃ l : Multiplicative (I → ℤ) →* B, ∀ x, f (l x) = k x := by
  classical
  let b (i : I) : Multiplicative (I → ℤ) := Multiplicative.ofAdd (Pi.single i 1)
  choose a ha using fun i : I => hf (k (b i))
  let l : Multiplicative (I → ℤ) →* B :=
    { toFun := fun z => PaletteBox.eval a (Multiplicative.toAdd z)
      map_one' := PaletteBox.eval_zero a
      map_mul' := fun _ _ => PaletteBox.eval_add _ _ _ }
  refine ⟨l,fun z => ?_⟩
  have hrepr : (∏ i : I, b i ^ (Multiplicative.toAdd z) i) = z := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    change (∑ i, (Multiplicative.toAdd z) i • Pi.single i (1 : ℤ)) = Multiplicative.toAdd z
    simp only [← Pi.single_smul', zsmul_eq_mul, mul_one, Finset.univ_sum_single]
    rfl
  change f (∏ i : I, a i ^ (Multiplicative.toAdd z) i) = k z
  simp only [map_prod,map_zpow,ha]
  conv_rhs => rw [← hrepr, map_prod]; simp only [map_zpow]

/-- A section with linearly bounded word lifts and finitely many defects after
projection through the abelian group. -/
structure FiniteDefectSection {H B Q : Type*} [Group H] [CommGroup B] [Group Q]
    (ρ : H →* B) (f : B →* Q) (T : Finset Q) where
  lift : Q → H
  lift_one : lift 1 = 1
  projects : ∀ v, f (ρ (lift v)) = v
  letters : Finset H
  words : ∀ R v, IsWord T R v → IsWord letters (R+1) (lift v)
  defects : Finset B
  defect_mem : ∀ u v, ρ (lift (u*v)) * (ρ (lift v))⁻¹ * (ρ (lift u))⁻¹ ∈ defects

theorem exists_finiteDefectSection {H B Q : Type*} [Group H] [CommGroup B]
    [CommGroup Q] [Group.FG Q] (ρ : H →* B) (hρ : Function.Surjective ρ)
    (f : B →* Q) (hf : Function.Surjective f) (T : Finset Q) :
    Nonempty (FiniteDefectSection ρ f T) := by
  classical
  obtain ⟨ι,J,fι,fJ,p,hp,e,⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod Q
  let F := Multiplicative (J → ℤ)
  let D := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  letI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : Finite D := inferInstanceAs (Finite ((i : ι) → Multiplicative (ZMod (p i ^ e i))))
  let E' : Q ≃* F × D :=
    E.trans ((MulEquiv.piMultiplicative (fun _ : J => ℤ)).symm.prodCongr (MulEquiv.refl D))
  let free : Q →* F := (MonoidHom.fst F D).comp E'.toMonoidHom
  let tor : Q →* D := (MonoidHom.snd F D).comp E'.toMonoidHom
  let emb : F →* Q := E'.symm.toMonoidHom.comp (MonoidHom.inl F D)
  obtain ⟨g,hg⟩ := flat_MetabelianProof_FiniteDefectSection_lift_free_hom f hf emb
  choose k hk using fun z : D => hf (E'.symm (1,z))
  let torsionLift (z : D) := if z = 1 then (1 : B) else k z
  have htor (z : D) : f (torsionLift z) = E'.symm (1,z) := by
    by_cases hz : z = 1
    · subst z
      rw [show torsionLift 1 = 1 from if_pos rfl, map_one]
      exact (map_one E'.symm).symm
    · simp [torsionLift,hz,hk]
  have htor1 : torsionLift 1 = 1 := if_pos rfl
  choose a ha using fun t : Q => hρ (g (free t))
  choose b hb using fun z : D => hρ (torsionLift z)
  let b' (z : D) := if z = 1 then (1 : H) else b z
  have hb' (z : D) : ρ (b' z) = torsionLift z := by
    by_cases hz : z = 1
    · subst z
      simp [b',htor1]
    · simp [b',hz,hb]
  let mathSection (v : Q) : B := g (free v) * torsionLift (tor v)
  have projMath (v : Q) : f (mathSection v) = v := by
    change f (g (free v) * torsionLift (tor v)) = v
    rw [map_mul,hg,htor]
    change E'.symm (free v,1) * E'.symm (1,tor v) = v
    rw [← map_mul]
    simpa [free,tor] using E'.symm_apply_apply v
  let Cost (v : Q) (r : ℕ) := IsWord T r v
  let selected (v : Q) : List Q := if h : ∃ n, Cost v n then (Nat.find_spec h).choose else []
  have hsel {v : Q} {R : ℕ} (hv : IsWord T R v) :
      (selected v).length ≤ R ∧ (∀ t ∈ selected v, t ∈ T) ∧ (selected v).prod = v := by
    have he : ∃ n, Cost v n := ⟨R,hv⟩
    simp only [selected,dif_pos he]
    rcases (Nat.find_spec he).choose_spec with ⟨hl,hm,hp⟩
    exact ⟨hl.trans (Nat.find_min' he hv),hm,hp⟩
  have hA (w : List Q) : ρ ((w.map a).prod) = g (free w.prod) := by
    induction w with
    | nil => simp
    | cons t w ih => simp [List.prod_cons,ha,ih]
  have cost1 : ∃ n, Cost 1 n := ⟨0,word_one T 0⟩
  let lift (v : Q) := if ∃ n, Cost v n then (if v = 1 then 1 else
    ((selected v).map a).prod * b' (tor v)) else (hρ (mathSection v)).choose
  have hLift (v : Q) : ρ (lift v) = mathSection v := by
    by_cases h : ∃ n, Cost v n
    · obtain ⟨R,hR⟩ := h
      by_cases hv : v = 1
      · subst v
        simp [lift,mathSection,htor1,cost1]
      · simp only [lift, if_pos (show ∃ n, Cost v n from ⟨R,hR⟩), if_neg hv]
        rw [map_mul,hA,(hsel hR).2.2,hb']
    · simpa only [lift, if_neg h] using (hρ (mathSection v)).choose_spec
  let B0 : Finset H := insert 1 (T.image a ∪ (Set.finite_range b').toFinset)
  let ds (q : D × D) := torsionLift (q.1*q.2) * (torsionLift q.2)⁻¹ * (torsionLift q.1)⁻¹
  let Ds := (Set.finite_range ds).toFinset
  refine ⟨⟨lift,by simp [lift,cost1],fun v => (congrArg f (hLift v)).trans (projMath v),
    B0,?_,Ds,?_⟩⟩
  · intro R v hv
    simp only [lift, if_pos (show ∃ n, Cost v n from ⟨R,hv⟩)]
    split_ifs with h1
    · exact word_one B0 _
    refine ⟨(selected v).map a ++ [b' (tor v)],?_,?_,by simp⟩
    · simpa only [List.length_append,List.length_map,List.length_singleton] using
        Nat.add_le_add_right (hsel hv).1 1
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((hsel hv).2.1 _ hs)))
      · have ht' : t = b' (tor v) := List.mem_singleton.mp ht
        subst t
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ ((Set.finite_range b').mem_toFinset.mpr ⟨_,rfl⟩))
  · intro u v
    simp only [hLift,Ds,Set.Finite.mem_toFinset]
    refine ⟨(tor u,tor v),?_⟩
    simp only [ds,mathSection,map_mul,mul_inv_rev]
    have cancel (a b x y z : B) :
        x*y⁻¹*z⁻¹ = (a*b*x)*(y⁻¹*b⁻¹)*(z⁻¹*a⁻¹) := by
      calc
        _ = (a*a⁻¹)*(b*b⁻¹)*(x*y⁻¹*z⁻¹) := by simp
        _ = _ := by ac_rfl
    exact cancel _ _ _ _ _

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverComparison -/
section

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite

open Set PaletteWord
open scoped Pointwise IsMulCommutative

variable {G X : Type*} [Group G] [MulAction G X] {A : Subgroup G} [A.Normal]

namespace QuotientStages

def stageProjection (Q : QuotientStages G A) (n : ℕ) : Q.ambient n →* Q.stage n :=
  ((QuotientGroup.mk' A).comp (Q.ambient n).subtype).codRestrict (Q.stage n) fun x => x.prop

theorem stageProjection_surjective (Q : QuotientStages G A) (n : ℕ) :
    Function.Surjective (Q.stageProjection n) := by
  rintro ⟨u,hu⟩
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective A u
  refine ⟨⟨g,?_⟩,Subtype.ext hg⟩
  change QuotientGroup.mk' A g ∈ Q.stage n
  rwa [hg]

abbrev stageStabilizer (Q : QuotientStages G A) (n : ℕ) (P : Subgroup (G ⧸ A)) :
    Subgroup (Q.stage n) := P.comap (Q.stage n).subtype

end QuotientStages

namespace CoverComparison

private def flat_MetabelianProof_CoverComparison_SignedLetter (w : List G) (g : G) : Prop := g ∈ w ∨ g⁻¹ ∈ w

private theorem flat_MetabelianProof_CoverComparison_signed_inv {w : List G} {g : G} (hg : flat_MetabelianProof_CoverComparison_SignedLetter w g) :
    flat_MetabelianProof_CoverComparison_SignedLetter w g⁻¹ := by
  exact hg.elim (fun h => Or.inr (by simpa using h)) Or.inl

private theorem flat_MetabelianProof_CoverComparison_signed_prod_inv (w u : List G)
    (hw : ∀ g ∈ u, flat_MetabelianProof_CoverComparison_SignedLetter w g) :
    ∀ g ∈ (u.map fun h => h⁻¹).reverse, flat_MetabelianProof_CoverComparison_SignedLetter w g := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact flat_MetabelianProof_CoverComparison_signed_inv (hw a ha)

private theorem flat_MetabelianProof_CoverComparison_lift_short_word (β : List (G ⧸ A)) {q : G ⧸ A}
    (hq : q ∈ Subgroup.closure {u | u ∈ β}) :
    ∃ r : ℕ, ∀ w : List G, w.map (QuotientGroup.mk' A) = β →
      ∃ u : List G, u.length ≤ r ∧ (∀ g ∈ u, flat_MetabelianProof_CoverComparison_SignedLetter w g) ∧
        QuotientGroup.mk' A u.prod = q := by
  induction hq using Subgroup.closure_induction with
  | mem q hq =>
    refine ⟨1,fun w hw => ?_⟩
    rw [← hw] at hq
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
    exact ⟨[g],by simp,by simp [flat_MetabelianProof_CoverComparison_SignedLetter,hg],by simp⟩
  | one =>
    exact ⟨0,fun _ _ => ⟨[],by simp,by simp,by simp⟩⟩
  | mul q q' _ _ iq iq' =>
    obtain ⟨r,hr⟩ := iq
    obtain ⟨r',hr'⟩ := iq'
    refine ⟨r+r',fun w hw => ?_⟩
    obtain ⟨u,hu,huS,huQ⟩ := hr w hw
    obtain ⟨v,hv,hvS,hvQ⟩ := hr' w hw
    exact ⟨u++v,by simpa using Nat.add_le_add hu hv,
      fun g hg => (List.mem_append.mp hg).elim (huS g) (hvS g),
      by rw [List.prod_append,map_mul,huQ,hvQ]⟩
  | inv q _ iq =>
    obtain ⟨r,hr⟩ := iq
    refine ⟨r,fun w hw => ?_⟩
    obtain ⟨u,hu,huS,huQ⟩ := hr w hw
    exact ⟨(u.map fun g => g⁻¹).reverse, by simpa using hu,
      flat_MetabelianProof_CoverComparison_signed_prod_inv w u huS, by rw [← List.prod_inv_reverse,map_inv,huQ]⟩

private theorem flat_MetabelianProof_CoverComparison_lift_finite_words (β : List (G ⧸ A)) (F : Finset (G ⧸ A)) :
    ∃ r : ℕ, ∀ q ∈ F, q ∈ Subgroup.closure {u | u ∈ β} →
      ∀ w : List G, w.map (QuotientGroup.mk' A) = β →
        ∃ u : List G, u.length ≤ r ∧ (∀ g ∈ u, flat_MetabelianProof_CoverComparison_SignedLetter w g) ∧
          QuotientGroup.mk' A u.prod = q := by
  classical
  have h (q : G ⧸ A) : ∃ r : ℕ, q ∈ Subgroup.closure {u | u ∈ β} →
      ∀ w : List G, w.map (QuotientGroup.mk' A) = β →
        ∃ u : List G, u.length ≤ r ∧ (∀ g ∈ u, flat_MetabelianProof_CoverComparison_SignedLetter w g) ∧
          QuotientGroup.mk' A u.prod = q := by
    by_cases hq : q ∈ Subgroup.closure {u | u ∈ β}
    · obtain ⟨r,hr⟩ := flat_MetabelianProof_CoverComparison_lift_short_word β hq
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h => (hq h).elim⟩
  choose r hr using h
  refine ⟨F.sup r,fun q hq hP w hw => ?_⟩
  obtain ⟨u,hu,hS,hπ⟩ := hr q hP w hw
  exact ⟨u,hu.trans (Finset.le_sup (f := r) hq),hS,hπ⟩

private def flat_MetabelianProof_CoverComparison_BoundedWord (D : Set G) (r : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ r ∧ (∀ t ∈ w, t ∈ D) ∧ w.prod = g

private theorem flat_MetabelianProof_CoverComparison_boundedWord_mono {D E : Set G} {r s : ℕ} {g : G}
    (hD : D ⊆ E) (hrs : r ≤ s) (h : flat_MetabelianProof_CoverComparison_BoundedWord D r g) : flat_MetabelianProof_CoverComparison_BoundedWord E s g := by
  obtain ⟨w,hw,hmem,hg⟩ := h
  exact ⟨w,hw.trans hrs,fun t ht => hD (hmem t ht),hg⟩

private theorem flat_MetabelianProof_CoverComparison_boundedWord_mul {D : Set G} {r s : ℕ} {a b : G}
    (ha : flat_MetabelianProof_CoverComparison_BoundedWord D r a) (hb : flat_MetabelianProof_CoverComparison_BoundedWord D s b) : flat_MetabelianProof_CoverComparison_BoundedWord D (r+s) (a*b) := by
  obtain ⟨w,hw,hwD,rfl⟩ := ha
  obtain ⟨v,hv,hvD,rfl⟩ := hb
  exact ⟨w++v,by simpa using Nat.add_le_add hw hv,
    fun g hg => (List.mem_append.mp hg).elim (hwD g) (hvD g),List.prod_append⟩

private theorem flat_MetabelianProof_CoverComparison_boundedWord_inv {D : Set G} {r : ℕ} {a : G}
    (hD : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D) (ha : flat_MetabelianProof_CoverComparison_BoundedWord D r a) : flat_MetabelianProof_CoverComparison_BoundedWord D r a⁻¹ := by
  obtain ⟨w,hw,hwD,rfl⟩ := ha
  refine ⟨(w.map fun g => g⁻¹).reverse,by simpa using hw,?_,(List.prod_inv_reverse w).symm⟩
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact hD (hwD _ ha)

theorem len_prod_le (L : ProperIntegerLength G) (a : ℕ) (w : List G)
    (h : ∀ g ∈ w, L.len g ≤ a) : L.len w.prod ≤ a*w.length := by
  induction w with
  | nil => simp [L.len_one]
  | cons g w ih =>
    have h₁ := L.len_mul g w.prod
    have h₂ := h g List.mem_cons_self
    have h₃ := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.prod_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem flat_MetabelianProof_CoverComparison_len_of_boundedWord (L : ProperIntegerLength G) {D : Set G} {a r : ℕ} {g : G}
    (h : flat_MetabelianProof_CoverComparison_BoundedWord D r g) (hD : ∀ t ∈ D, L.len t ≤ a) : L.len g ≤ a*r := by
  obtain ⟨w,hw,hwD,rfl⟩ := h
  exact (len_prod_le L a w fun t ht => hD _ (hwD t ht)).trans (Nat.mul_le_mul_left _ hw)

private theorem flat_MetabelianProof_CoverComparison_fixing_prod (w : List G) (x : X) (h : ∀ g ∈ w, g • x = x) : w.prod • x = x := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [List.prod_cons, mul_smul, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    exact h g List.mem_cons_self

/-- For a fixed finite set of test moves, bounded stabilizer witnesses give
uniformly bounded horizontal replacements whenever the projected move lies
in the projected stabilizer. -/
theorem exists_finite_witnessRepairs (L : ProperIntegerLength G)
    (P : Subgroup (G ⧸ A)) (β : List (G ⧸ A))
    (hP : Subgroup.closure {q | q ∈ β} = P) (F : Finset G) :
    ∃ B : ℕ, ∀ (x : X) (a : ℕ) (w : List G), w.map (QuotientGroup.mk' A) = β →
      (∀ g ∈ w, g • x = x ∧ L.len g ≤ a) →
      ∀ g ∈ F, QuotientGroup.mk' A g ∈ P →
        ∃ y ∈ A, y • x = g • x ∧ L.len y ≤ L.len g + B*a := by
  classical
  obtain ⟨B,hB⟩ := flat_MetabelianProof_CoverComparison_lift_finite_words β (F.image (QuotientGroup.mk' A))
  refine ⟨B,fun x a w hw hwfix g hg hgP => ?_⟩
  obtain ⟨u,hu,hLetter,huπ⟩ := hB _ (Finset.mem_image_of_mem _ hg) (hP.symm ▸ hgP) w hw
  have hWord (z : G) (hz : z ∈ u) : z • x = x ∧ L.len z ≤ a := by
    rcases hLetter z hz with hz|hz
    · exact hwfix z hz
    · obtain ⟨hfix,hlen⟩ := hwfix _ hz
      exact ⟨by calc
        z • x = z • (z⁻¹ • x) := congrArg (fun q : X => z • q) hfix.symm
        _ = x := smul_inv_smul _ _, by simpa only [L.len_inv] using hlen⟩
  have huX := flat_MetabelianProof_CoverComparison_fixing_prod u x (fun z hz => (hWord z hz).1)
  have huLen := (len_prod_le L a u fun z hz => (hWord z hz).2).trans (Nat.mul_le_mul_left _ hu)
  refine ⟨g*u.prod⁻¹,(QuotientGroup.eq_one_iff _).mp ?_,?_,?_⟩
  · change QuotientGroup.mk' A (g*u.prod⁻¹) = 1
    rw [map_mul,map_inv,huπ,mul_inv_cancel]
  · have huInv : u.prod⁻¹ • x = x := by
      calc
        _ = u.prod⁻¹ • (u.prod • x) := congrArg (fun z : X => u.prod⁻¹ • z) huX.symm
        _ = _ := inv_smul_smul _ _
    rw [mul_smul,huInv]
  · refine (L.len_mul _ _).trans (Nat.add_le_add_left ?_ _)
    simpa only [L.len_inv,Nat.mul_comm B a] using huLen

/-- A finite list of projected displacements needs only boundedly many
witness letters to correct them. -/
private theorem flat_MetabelianProof_CoverComparison_exists_word_correctors [IsMulCommutative (G ⧸ A)]
    (L : ProperIntegerLength G) {H : Subgroup G}
    (D W : Set G) (hD : Controlled A H D)
    (hInv : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D) (hWD : W ⊆ D)
    (P : Subgroup (G ⧸ A)) (β : List (G ⧸ A)) (hP : Subgroup.closure {q | q ∈ β} = P)
    (F : Finset (G ⧸ A)) :
    ∃ c j : ℕ, 1 ≤ c ∧
      ∀ (w : List G) (x : X) (a r : ℕ) (b τ : G),
        w.map (QuotientGroup.mk' A) = β →
        (∀ g ∈ w, g ∈ W ∧ g • x = x ∧ L.len g ≤ a) →
        flat_MetabelianProof_CoverComparison_BoundedWord D r b → flat_MetabelianProof_CoverComparison_BoundedWord D r τ →
        QuotientGroup.mk' A b ∈ F → QuotientGroup.mk' A b ∈ P →
        ∃ y ∈ horizontalSubgroup A L (c*(r+1)),
          L.len y ≤ L.len b + 2*L.len τ + j*a ∧ y • (τ • x) = b • (τ • x) := by
  obtain ⟨c,hc,hcontrolled⟩ := controlled_horizontal_word L D hD
  obtain ⟨j,hj⟩ := flat_MetabelianProof_CoverComparison_lift_finite_words β F
  refine ⟨c*(j+3),j,one_le_mul_of_one_le_of_one_le hc (by omega),
    fun w x a r b τ hw hW hb hτ hbF hbP => ?_⟩
  obtain ⟨u,hu,huS,huP⟩ := hj _ hbF (hP.symm ▸ hbP) w hw
  have hLetters (g : G) (hg : g ∈ u) : g ∈ D ∧ g • x = x ∧ L.len g ≤ a := by
    rcases huS g hg with hg'|hg'
    · exact ⟨hWD (hW g hg').1,(hW g hg').2⟩
    · obtain ⟨hmem,hfix,hlen⟩ := hW _ hg'
      exact ⟨by simpa only [inv_inv] using hInv (hWD hmem),
        by calc
          g • x = g • (g⁻¹ • x) := congrArg (fun z : X => g • z) hfix.symm
          _ = x := smul_inv_smul _ _, by simpa only [L.len_inv] using hlen⟩
  have hWord : flat_MetabelianProof_CoverComparison_BoundedWord D j u.prod := ⟨u,hu,fun g hg => (hLetters g hg).1,rfl⟩
  have hProd := flat_MetabelianProof_CoverComparison_fixing_prod u x (fun g hg => (hLetters g hg).2.1)
  have hLen := (len_prod_le L a u fun g hg => (hLetters g hg).2.2).trans (Nat.mul_le_mul_left _ hu)
  have hWord' := flat_MetabelianProof_CoverComparison_boundedWord_mul
    (flat_MetabelianProof_CoverComparison_boundedWord_mul (flat_MetabelianProof_CoverComparison_boundedWord_mul hb hτ) (flat_MetabelianProof_CoverComparison_boundedWord_inv hInv hWord)) (flat_MetabelianProof_CoverComparison_boundedWord_inv hInv hτ)
  obtain ⟨v,hv,vD,vEq⟩ := hWord'
  obtain ⟨hA,hfix⟩ := corrected_move x b τ u.prod hProd huP
  have hv' : v.length+1 ≤ (j+3)*(r+1) := by
    rw [Nat.mul_succ,Nat.add_mul]
    omega
  have hyv : b*τ*u.prod⁻¹*τ⁻¹ ∈ horizontalSubgroup A L (c*(v.length+1)) :=
    vEq ▸ hcontrolled v vD (vEq.symm ▸ hA)
  have h₁ := L.len_mul (b*τ*u.prod⁻¹) τ⁻¹
  have h₂ := L.len_mul (b*τ) u.prod⁻¹
  have h₃ := L.len_mul b τ
  rw [L.len_inv] at h₁ h₂
  refine ⟨_, ?_, ?_, hfix⟩
  · rw [Nat.mul_assoc]
    exact horizontalSubgroup_mono L (Nat.mul_le_mul_left _ hv') hyv
  · rw [Nat.mul_comm j a]
    omega

end CoverComparison

namespace QuotientStages

abbrev StageQuotient (Q : QuotientStages G A) (n : ℕ) (P : Subgroup (G ⧸ A))
    [IsMulCommutative (G ⧸ A)] := (Q.stage n) ⧸ Q.stageStabilizer n P

def stageQuotientProjection [IsMulCommutative (G ⧸ A)]
    (Q : QuotientStages G A) (n : ℕ) (P : Subgroup (G ⧸ A)) :
    Q.ambient n →* Q.StageQuotient n P :=
  (QuotientGroup.mk' (Q.stageStabilizer n P)).comp (Q.stageProjection n)

theorem ambient_contains_kernel (Q : QuotientStages G A) (n : ℕ) : A ≤ Q.ambient n := by
  intro g hg
  change QuotientGroup.mk' A g ∈ Q.stage n
  rw [show QuotientGroup.mk' A g = 1 from (QuotientGroup.eq_one_iff g).mpr hg]
  exact Subgroup.one_mem _

private theorem flat_MetabelianProof_CoverComparison_controlled_projection_finite (Q : QuotientStages G A) (n : ℕ)
    {C : Set G} (hC : Controlled A (Q.ambient n) C) :
    ((QuotientGroup.mk' A) '' C).Finite := by
  obtain ⟨D,hDA,_,F,hF,_,hCF⟩ := hC
  refine (hF.image (QuotientGroup.mk' A)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨d,hd,f,hf,rfl⟩ := hCF hg
  refine ⟨f,hf,?_⟩
  rw [map_mul,show QuotientGroup.mk' A d = 1 from (QuotientGroup.eq_one_iff d).mpr (hDA hd),
    one_mul]

/-- The two slot comparisons with a common horizontal generator radius, fixed
before the actual label and stabilizer-witness length bounds. -/
structure StageComparisons [IsMulCommutative (G ⧸ A)]
    (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    (P : Subgroup (G ⧸ A)) (hP : P ≤ Q.stage n) (C W : Set G)
    (T : Finset (Q.StageQuotient n P)) (X : Type*) [MulAction G X] where
  lift : Q.StageQuotient n P → Q.ambient n
  lift_one : lift 1 = 1
  projects : ∀ v, Q.stageQuotientProjection n P (lift v) = v
  slope : ℕ
  slope_pos : 1 ≤ slope
  lengthBound : ℕ → ℕ → ℕ
  first : ∀ (R a : ℕ) (x : X), Q.projectedStabilizer n x = ⟨P,hP⟩ →
    Q.HasWitness L n W x a → ∀ (g : Q.ambient n), g.val ∈ C → L.len g.val ≤ a →
    ∀ v, IsWord T R v → IsWord T R (v*(Q.stageQuotientProjection n P g)⁻¹) →
      ∃ y ∈ horizontalSubgroup A L (slope*(R+1)), L.len y ≤ lengthBound R a ∧
        y • ((lift v).val • x) = (lift (v*(Q.stageQuotientProjection n P g)⁻¹)).val • (g.val • x)
  second : ∀ (R a : ℕ) (x : X), Q.projectedStabilizer n x = ⟨P,hP⟩ →
    Q.HasWitness L n W x a → ∀ u v, IsWord T R u → IsWord T R v → IsWord T R (u*v) →
      ∃ y ∈ horizontalSubgroup A L (slope*(R+1)), L.len y ≤ lengthBound R a ∧
        y • ((lift u).val • ((lift v).val • x)) = (lift (u*v)).val • x

open CoverComparison in
set_option maxHeartbeats 2000000 in
theorem exists_stageComparisons [IsMulCommutative (G ⧸ A)]
    (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    (P : Subgroup (G ⧸ A)) (hP : P ≤ Q.stage n) (C W : Set G)
    (hC : Controlled A (Q.ambient n) C) (hW : Controlled A (Q.ambient n) W)
    (T : Finset (Q.StageQuotient n P)) : Nonempty (Q.StageComparisons L n P hP C W T X) := by
  classical
  let ρ := Q.stageProjection n
  let f := QuotientGroup.mk' (Q.stageStabilizer n P)
  let Λ := Q.StageQuotient n P
  letI : Group.FG (Q.stage n) := (Group.fg_iff_subgroup_fg (Q.stage n)).mpr (Q.finitelyGenerated n)
  letI : Group.FG Λ := Group.fg_of_surjective (QuotientGroup.mk'_surjective (Q.stageStabilizer n P))
  obtain ⟨s⟩ := exists_finiteDefectSection ρ (Q.stageProjection_surjective n) f
    (QuotientGroup.mk'_surjective _) T
  let σ (v : Λ) : G := (s.lift v).val
  let π : G →* G ⧸ A := QuotientGroup.mk' A
  let ι : Q.stage n →* G ⧸ A := (Q.stage n).subtype
  let S := s.letters.image ((Q.ambient n).subtype)
  let B := (C ∪ W ∪ (S : Set G))
  let D := B ∪ B⁻¹
  have hB : Controlled A (Q.ambient n) B := (hC.union hW).union
    (Controlled.of_finite S.finite_toSet (by
      intro g hg
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hg
      exact v.prop))
  have hD : Controlled A (Q.ambient n) D := hB.union hB.inv
  have hInv : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D := by
    intro g hg
    rcases hg with h|h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  let δ (u : G ⧸ A) : Λ := if h : u ∈ Q.stage n then f ⟨u,h⟩ else 1
  let F₀ := (Q.flat_MetabelianProof_CoverComparison_controlled_projection_finite n hC).toFinset
  let F₁ := s.defects.image ι
  let F₂ := F₀.image (fun b => b*(π (σ (δ b)))⁻¹)
  let F := F₁ ∪ F₁⁻¹ * F₂
  let β := Q.generators n ⟨P,hP⟩
  obtain ⟨c,j,hc,hfix⟩ := flat_MetabelianProof_CoverComparison_exists_word_correctors L D W hD hInv
    (fun _ hg => Or.inl (Or.inl (Or.inr hg))) P β (Q.generate n ⟨P,hP⟩) F
      (X := X)
  let M := S.sup L.len
  let bound (R a : ℕ) := 7*(M*(R+1)) + (j+1)*a
  have hWordS {R : ℕ} {v : Λ} (hv : IsWord T R v) :
      flat_MetabelianProof_CoverComparison_BoundedWord (S : Set G) (R+1) (σ v) :=
    word_map (Q.ambient n).subtype (fun g hg => Finset.mem_image_of_mem _ hg) (s.words R v hv)
  have hsword {R : ℕ} {v : Λ} (hv : IsWord T R v) : flat_MetabelianProof_CoverComparison_BoundedWord D (R+1) (σ v) :=
    flat_MetabelianProof_CoverComparison_boundedWord_mono (fun _ hg => Or.inl (Or.inr hg)) le_rfl (hWordS hv)
  have hslen {R : ℕ} {v : Λ} (hv : IsWord T R v) : L.len (σ v) ≤ M*(R+1) :=
    flat_MetabelianProof_CoverComparison_len_of_boundedWord L (hWordS hv) (fun _ hg => Finset.le_sup hg)
  have run (R a : ℕ) (x : X) (hx : Q.projectedStabilizer n x = ⟨P,hP⟩)
      (hWx : Q.HasWitness L n W x a) (b τ : Q.ambient n)
      (hb : flat_MetabelianProof_CoverComparison_BoundedWord D (3*(R+1)) b.val) (hτ : flat_MetabelianProof_CoverComparison_BoundedWord D (3*(R+1)) τ.val)
      (hbF : π b.val ∈ F) (hbQ : f (ρ b) = 1)
      (hblen : L.len b.val + 2*L.len τ.val + j*a ≤ bound R a) :
      ∃ y ∈ horizontalSubgroup A L ((4*c)*(R+1)), L.len y ≤ bound R a ∧
        y • (τ.val • x) = b.val • (τ.val • x) := by
    obtain ⟨w,hw,hwLetters⟩ := hWx
    rw [hx] at hw
    have hbP : π b.val ∈ P := (QuotientGroup.eq_one_iff (ρ b)).mp hbQ
    obtain ⟨y,hy,hylen,hyfix⟩ := hfix w x a (3*(R+1)) b.val τ.val hw hwLetters hb hτ hbF hbP
    have hMul : c*(3*(R+1)+1) ≤ (4*c)*(R+1) := by
      calc
        _ ≤ c*(4*(R+1)) := Nat.mul_le_mul_left c (by omega)
        _ = _ := by ring
    exact ⟨y,horizontalSubgroup_mono L hMul hy,hylen.trans hblen,hyfix⟩
  refine ⟨⟨s.lift,s.lift_one,s.projects,4*c,by omega,bound,?_,?_⟩⟩
  · intro R a x hx hWx g hg hglen v hv hV'
    let k := f (ρ g)
    let w := v*k⁻¹
    let b := s.lift w * g * (s.lift v)⁻¹
    let τ := s.lift v
    have hwv : w*k = v := by
      change (v*k⁻¹)*k = v
      rw [mul_assoc,inv_mul_cancel,mul_one]
    have hgword : flat_MetabelianProof_CoverComparison_BoundedWord D 1 g.val :=
      ⟨[g.val],by simp,by simpa using (show g.val ∈ D from Or.inl (Or.inl (Or.inl hg))),by simp⟩
    have hb : flat_MetabelianProof_CoverComparison_BoundedWord D (3*(R+1)) b.val := by
      change flat_MetabelianProof_CoverComparison_BoundedWord D _ (σ w * g.val * (σ v)⁻¹)
      exact flat_MetabelianProof_CoverComparison_boundedWord_mono (fun _ h => h) (by omega)
        (flat_MetabelianProof_CoverComparison_boundedWord_mul (flat_MetabelianProof_CoverComparison_boundedWord_mul (hsword hV') hgword) (flat_MetabelianProof_CoverComparison_boundedWord_inv hInv (hsword hv)))
    have hτ := flat_MetabelianProof_CoverComparison_boundedWord_mono (fun _ h => h) (by omega : R+1 ≤ 3*(R+1)) (hsword hv)
    have hDef : π (σ v) * (π (σ k))⁻¹ * (π (σ w))⁻¹ ∈ F₁ := by
      refine Finset.mem_image.mpr ⟨ρ (s.lift (w*k)) * (ρ (s.lift k))⁻¹ * (ρ (s.lift w))⁻¹,
        s.defect_mem w k,?_⟩
      simp only [map_mul,map_inv,hwv]
      rfl
    have hGc : π g.val * (π (σ k))⁻¹ ∈ F₂ := by
      refine Finset.mem_image.mpr ⟨π g.val,?_ ,?_⟩
      · exact (Set.Finite.mem_toFinset _).mpr ⟨g.val,hg,rfl⟩
      · have hδ : δ (π g.val) = k := dif_pos g.prop
        rw [hδ]
    have hπEq : π b.val =
        (π (σ v) * (π (σ k))⁻¹ * (π (σ w))⁻¹)⁻¹ * (π g.val * (π (σ k))⁻¹) := by
      change π (σ w * g.val * (σ v)⁻¹) = _
      simp only [map_mul,map_inv,mul_inv_rev,inv_inv]
      calc
        _ = (π (σ k) * (π (σ k))⁻¹) * (π (σ w) * π g.val * (π (σ v))⁻¹) := by simp
        _ = _ := by ac_rfl
    have hbF : π b.val ∈ F := by
      apply Finset.mem_union_right
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,hDef,rfl⟩,_,hGc,hπEq.symm⟩
    have hbQ : f (ρ b) = 1 := by
      simp only [b,map_mul,map_inv,s.projects]
      change (v*k⁻¹)*k*v⁻¹ = (1 : Λ)
      rw [hwv,mul_inv_cancel]
    have hbound : L.len b.val + 2*L.len τ.val + j*a ≤ bound R a := by
      have h₁ := L.len_mul (σ w*g.val) (σ v)⁻¹
      have h₂ := L.len_mul (σ w) g.val
      have h₃ : L.len (σ w) ≤ M*(R+1) := hslen hV'
      have h₄ := hslen hv
      rw [L.len_inv] at h₁
      change L.len (σ w*g.val*(σ v)⁻¹) + 2*L.len (σ v) + j*a ≤ _
      dsimp only [bound]
      rw [Nat.add_mul,one_mul]
      omega
    obtain ⟨y,hy,hyl,hyx⟩ := run R a x hx hWx b τ hb hτ hbF hbQ hbound
    refine ⟨y,hy,hyl,hyx.trans ?_⟩
    change (σ w*g.val*(σ v)⁻¹) • (σ v • x) = σ w • (g.val • x)
    simp [mul_smul]
  · intro R a x hx hWx u v hu hv huv
    let b := s.lift (u*v) * (s.lift v)⁻¹ * (s.lift u)⁻¹
    let τ := s.lift u * s.lift v
    have hb : flat_MetabelianProof_CoverComparison_BoundedWord D (3*(R+1)) b.val := by
      change flat_MetabelianProof_CoverComparison_BoundedWord D _ (σ (u*v)*(σ v)⁻¹*(σ u)⁻¹)
      exact flat_MetabelianProof_CoverComparison_boundedWord_mono (fun _ h => h) (by omega)
        (flat_MetabelianProof_CoverComparison_boundedWord_mul (flat_MetabelianProof_CoverComparison_boundedWord_mul (hsword huv) (flat_MetabelianProof_CoverComparison_boundedWord_inv hInv (hsword hv)))
          (flat_MetabelianProof_CoverComparison_boundedWord_inv hInv (hsword hu)))
    have hτ : flat_MetabelianProof_CoverComparison_BoundedWord D (3*(R+1)) τ.val := by
      change flat_MetabelianProof_CoverComparison_BoundedWord D _ (σ u*σ v)
      exact flat_MetabelianProof_CoverComparison_boundedWord_mono (fun _ h => h) (by omega) (flat_MetabelianProof_CoverComparison_boundedWord_mul (hsword hu) (hsword hv))
    have hbF : π b.val ∈ F := by
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨_,s.defect_mem u v,?_⟩
      simp only [b,map_mul,map_inv]
      rfl
    have hbQ : f (ρ b) = 1 := by
      simp only [b,map_mul,map_inv,s.projects]
      rw [mul_assoc u v v⁻¹,mul_inv_cancel,mul_one,mul_inv_cancel]
    have hbound : L.len b.val + 2*L.len τ.val + j*a ≤ bound R a := by
      have h₁ := L.len_mul (σ (u*v)*(σ v)⁻¹) (σ u)⁻¹
      have h₂ := L.len_mul (σ (u*v)) (σ v)⁻¹
      have h₃ := L.len_mul (σ u) (σ v)
      have h₄ := hslen hu
      have h₅ := hslen hv
      have h₆ := hslen huv
      rw [L.len_inv] at h₁ h₂
      change L.len (σ (u*v)*(σ v)⁻¹*(σ u)⁻¹) + 2*L.len (σ u*σ v) + j*a ≤ _
      dsimp only [bound]
      rw [Nat.add_mul,one_mul]
      omega
    obtain ⟨y,hy,hyl,hyx⟩ := run R a x hx hWx b τ hb hτ hbF hbQ hbound
    rw [show τ.val • x = σ u • (σ v • x) from mul_smul _ _ _] at hyx
    refine ⟨y,hy,hyl,hyx.trans ?_⟩
    change (σ (u*v)*(σ v)⁻¹*(σ u)⁻¹) • (σ u • (σ v • x)) = σ (u*v) • x
    simp [mul_smul]

theorem StageComparisons.orbit_separated [IsMulCommutative (G ⧸ A)]
    {Q : QuotientStages G A} {L : ProperIntegerLength G} {n : ℕ}
    {P : Subgroup (G ⧸ A)} {hP : P ≤ Q.stage n} {C W : Set G}
    {T : Finset (Q.StageQuotient n P)} (S : Q.StageComparisons L n P hP C W T X)
    (x : X) (hx : Q.projectedStabilizer n x = ⟨P,hP⟩)
    (u v : Q.StageQuotient n P) (hu : u ≠ 1) :
    ¬ moveRel (A : Set G) ((S.lift v).val • x) ((S.lift u).val • ((S.lift v).val • x)) := by
  rintro ⟨a,ha,he⟩
  let o := (S.lift v).val
  let g := (S.lift u).val
  let t := o⁻¹*a⁻¹*g*o
  let π : G →* G ⧸ A := QuotientGroup.mk' A
  have hFix : t • x = x := by
    change (o⁻¹*a⁻¹*g*o) • x = x
    simp only [mul_smul]
    change a • (o • x) = g • (o • x) at he
    rw [← he,inv_smul_smul,inv_smul_smul]
  have hProj : π t = π g := by
    change π (o⁻¹*a⁻¹*g*o) = π g
    simp only [map_mul,map_inv,show π a = 1 from (QuotientGroup.eq_one_iff a).mpr ha,
      inv_one,mul_one]
    calc
      _ = (π o)⁻¹ * π o * π g := by ac_rfl
      _ = _ := by simp
  have hfixP : π t ∈ (Q.projectedStabilizer n x).val := by
    refine ⟨?_,⟨t,hFix,rfl⟩⟩
    rw [hProj]
    exact (S.lift u).prop
  rw [hx,hProj] at hfixP
  apply hu
  rw [← S.projects u]
  exact (QuotientGroup.eq_one_iff (Q.stageProjection n (S.lift u))).mpr hfixP

end QuotientStages
end MetabelianHyperfinite

end

/- Source: MetabelianProof.PaletteGraph -/
section

/- Adapted from the checked local Hirsch hyperfiniteness development. -/

set_option autoImplicit false

open Set

namespace LocalHirschHyperfinite
namespace FiniteNeighborColoring

variable {X : Type*} {d : ℕ}

/-- The finite maps list the oriented neighbors. Fixed points are ignored. -/
def Proper {C : Type*} (edge : Fin d → X → X) (c : X → C) : Prop :=
  ∀ i x, edge i x ≠ x → c x ≠ c (edge i x)

def Symmetric (edge : Fin d → X → X) : Prop :=
  ∀ i x, edge i x ≠ x → ∃ j, edge j (edge i x) = x

private theorem flat_MetabelianProof_PaletteGraph_exists_freshColor (colors : Fin d → Fin (d+1)) :
    ∃ i : Fin (d+1), ∀ j, i ≠ colors j := by
  classical
  let used := Finset.univ.image colors
  have h : ∃ i : Fin (d+1), i ∉ used := by
    by_contra! hc
    have hsub : Finset.univ ⊆ used := fun i _ => hc i
    have hcard : (Finset.univ : Finset (Fin (d+1))).card ≤
        (Finset.univ : Finset (Fin d)).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at hcard
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun j hEq => hi (hEq.symm ▸ Finset.mem_image_of_mem colors (Finset.mem_univ j))⟩

noncomputable def freshColor (colors : Fin d → Fin (d+1)) : Fin (d+1) :=
  (flat_MetabelianProof_PaletteGraph_exists_freshColor colors).choose

theorem freshColor_ne (colors : Fin d → Fin (d+1)) (j : Fin d) :
    freshColor colors ≠ colors j := by
  exact (flat_MetabelianProof_PaletteGraph_exists_freshColor colors).choose_spec j

/-- Give a vertex its permanent color when its seed color is reached. -/
noncomputable def greedyState (edge : Fin d → X → X) (seed : X → ℕ) :
    ℕ → X → Fin (d+1)
  | 0, _ => 0
  | n+1, x => if seed x = n then
      freshColor (fun i => greedyState edge seed n (edge i x))
    else greedyState edge seed n x

noncomputable def greedyColor (edge : Fin d → X → X) (seed : X → ℕ) (x : X) : Fin (d+1) :=
  greedyState edge seed (seed x + 1) x

theorem greedyState_stabilizes (edge : Fin d → X → X) (seed : X → ℕ)
    (x : X) {n : ℕ} (h : seed x < n) :
    greedyState edge seed n x = greedyColor edge seed x := by
  change greedyState edge seed n x = greedyState edge seed (seed x+1) x
  refine Nat.le_induction rfl (fun k hk ih => ?_) n (Nat.succ_le_of_lt h)
  rw [greedyState,if_neg (by omega)]
  exact ih

theorem greedyColor_proper (edge : Fin d → X → X) (hSym : Symmetric edge)
    {seed : X → ℕ} (hseed : Proper edge seed) : Proper edge (greedyColor edge seed) := by
  have low (x : X) (i : Fin d) (hle : seed (edge i x) < seed x) :
      greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
    change greedyState edge seed (seed x+1) x ≠ greedyColor edge seed (edge i x)
    rw [greedyState,if_pos rfl]
    have h := greedyState_stabilizes edge seed (edge i x) hle
    rw [← h]
    exact freshColor_ne _ i
  intro i x hne
  cases lt_or_gt_of_ne (hseed i x hne) with
  | inl h =>
    obtain ⟨j,hj⟩ := hSym i x hne
    have hh := low (edge i x) j (by simpa only [hj] using h)
    rw [hj] at hh
    exact hh.symm
  | inr h => exact low x i h

section Measurable
variable [MeasurableSpace X]

theorem greedyColor_measurable (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i))
    {seed : X → ℕ} (hseed : Measurable seed) : Measurable (greedyColor edge seed) := by
  classical
  have hstate (n : ℕ) : Measurable (greedyState edge seed n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have htuple : Measurable (fun x i => greedyState edge seed n (edge i x)) :=
        measurable_pi_lambda _ (fun i => ih.comp (he i))
      have htest : MeasurableSet {x | seed x = n} :=
        hseed (measurableSet_singleton n)
      exact ((measurable_of_countable freshColor).comp htuple).piecewise htest ih
  have hprod : Measurable (fun p : ℕ × X => greedyState edge seed (p.1+1) p.2) :=
    measurable_from_prod_countable_right (fun n => hstate (n+1))
  exact hprod.comp (hseed.prodMk measurable_id)

theorem exists_countable_seed [MeasurableSpace.CountablySeparated X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) :
    ∃ c : X → ℕ, Measurable c ∧ Proper edge c := by
  classical
  obtain ⟨b,hb,hbInj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let test (n : ℕ) (x : X) : Prop :=
    ∀ i : Fin d, edge i x = x ∨ ∃ k : Fin n, b x k.val ≠ b (edge i x) k.val
  have hex (x : X) : ∃ n, test n x := by
    have hw (i : Fin d) : ∃ k, edge i x ≠ x → b x k ≠ b (edge i x) k := by
      by_cases h : edge i x = x
      · exact ⟨0,fun hn => (hn h).elim⟩
      · have hneq : b x ≠ b (edge i x) := fun hh => h (hbInj hh.symm)
        have he : ∃ k, b x k ≠ b (edge i x) k := by
          by_contra! hn
          exact hneq (funext hn)
        obtain ⟨k,hk⟩ := he
        exact ⟨k,fun _ => hk⟩
    choose k hk using hw
    let n := (Finset.univ : Finset (Fin d)).sup k + 1
    refine ⟨n,fun i => ?_⟩
    by_cases hi : edge i x = x
    · exact Or.inl hi
    · have hlt : k i < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
      exact Or.inr ⟨⟨k i,hlt⟩,hk i hi⟩
  have hm (n : ℕ) : MeasurableSet {x | test n x} := by
    have heq : {x | test n x} =
        ⋂ i : Fin d, {x | edge i x = x} ∪
          ⋃ k : Fin n, {x | b x k.val ≠ b (edge i x) k.val} := by
      ext x
      simp [test]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    have hE : {x | edge i x = x} = {x | b (edge i x) = b x} := by
      ext x
      simp [hbInj.eq_iff]
    rw [hE]
    refine (measurableSet_eq_fun (hb.comp (he i)) hb).union (MeasurableSet.iUnion fun k => ?_)
    exact (measurableSet_eq_fun ((measurable_pi_apply k.val).comp hb)
      ((measurable_pi_apply k.val).comp (hb.comp (he i)))).compl
  let Code := Σ n : ℕ, Fin n → Bool
  obtain ⟨enc,henc⟩ := exists_injective_nat Code
  let code (n : ℕ) (x : X) := enc ⟨n,fun i => b x i.val⟩
  have hcode (n : ℕ) : Measurable (code n) := by
    let f (u : Fin n → Bool) := enc ⟨n,u⟩
    exact (measurable_of_countable f).comp
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp hb))
  let depth (x : X) := Nat.find (hex x)
  let seed (x : X) := code (depth x) x
  refine ⟨seed,Measurable.find hcode hm hex,?_⟩
  intro i x hi heq
  have hEq : (⟨depth x,fun j => b x j.val⟩ : Code) =
      ⟨depth (edge i x),fun j => b (edge i x) j.val⟩ := henc heq
  have hDepth : depth x = depth (edge i x) := congrArg Sigma.fst hEq
  have hx := (Nat.find_spec (hex x) i).resolve_left hi
  obtain ⟨j,hj⟩ := hx
  let read (s : Code) := if h : j.val < s.1 then s.2 ⟨j.val,h⟩ else false
  have hbit := congrArg read hEq
  have hi₁ : j.val < depth x := j.isLt
  have hi₂ : j.val < depth (edge i x) := hDepth ▸ hi₁
  exact hj (by simpa only [read,dif_pos hi₁,dif_pos hi₂] using hbit)

/-- A symmetric finite enumeration of Borel neighbors admits a proper Borel coloring. -/
theorem exists_borel_greedy_coloring [StandardBorelSpace X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) (hs : Symmetric edge) :
    ∃ c : X → Fin (d+1), Measurable c ∧ Proper edge c := by
  obtain ⟨seed,hm,hproper⟩ := exists_countable_seed edge he
  exact ⟨greedyColor edge seed,greedyColor_measurable edge he hm,greedyColor_proper edge hs hproper⟩

end Measurable
end FiniteNeighborColoring
end LocalHirschHyperfinite

end

/- Source: MetabelianProof.PaletteCenters -/
section

set_option autoImplicit false
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d : ℕ}

private def flat_MetabelianProof_PaletteCenters_close (edge : Fin d → X → X) (S : Set X) : Set X :=
  S ∪ ⋃ i, edge i ⁻¹' S

private theorem flat_MetabelianProof_PaletteCenters_inClose (edge : Fin d → X → X) (S : Set X) (x : X) :
    x ∈ flat_MetabelianProof_PaletteCenters_close edge S ↔ x ∈ S ∨ ∃ i, edge i x ∈ S := by
  simp [flat_MetabelianProof_PaletteCenters_close]

private theorem flat_MetabelianProof_PaletteCenters_close_measurable [MeasurableSpace X] {edge : Fin d → X → X}
    (he : ∀ i, Measurable (edge i)) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (flat_MetabelianProof_PaletteCenters_close edge S) :=
  hS.union (MeasurableSet.iUnion fun i => he i hS)

private theorem flat_MetabelianProof_PaletteCenters_close_mono (edge : Fin d → X → X) {S U : Set X} (h : S ⊆ U) :
    flat_MetabelianProof_PaletteCenters_close edge S ⊆ flat_MetabelianProof_PaletteCenters_close edge U := by
  intro x hx
  rw [flat_MetabelianProof_PaletteCenters_inClose] at hx ⊢
  exact hx.imp (fun hx => h hx) (fun ⟨i,hi⟩ => ⟨i,h hi⟩)

private def flat_MetabelianProof_PaletteCenters_Independent (edge : Fin d → X → X) (S : Set X) : Prop :=
  ∀ (i : Fin d) (x : X), x ∈ S → edge i x ∈ S → edge i x = x

private def flat_MetabelianProof_PaletteCenters_centers (edge : Fin d → X → X) : List (Set X) → Set X
  | [] => ∅
  | U :: L => flat_MetabelianProof_PaletteCenters_centers edge L ∪ (U \ flat_MetabelianProof_PaletteCenters_close edge (flat_MetabelianProof_PaletteCenters_centers edge L))

private theorem flat_MetabelianProof_PaletteCenters_centers_spec [MeasurableSpace X] {edge : Fin d → X → X}
    (he : ∀ i, Measurable (edge i)) (hs : Symmetric edge) (L : List (Set X))
    (hL : ∀ U ∈ L, MeasurableSet U ∧ flat_MetabelianProof_PaletteCenters_Independent edge U) :
    MeasurableSet (flat_MetabelianProof_PaletteCenters_centers edge L) ∧ flat_MetabelianProof_PaletteCenters_Independent edge (flat_MetabelianProof_PaletteCenters_centers edge L) ∧
      ∀ U ∈ L, U ⊆ flat_MetabelianProof_PaletteCenters_close edge (flat_MetabelianProof_PaletteCenters_centers edge L) := by
  induction L with
  | nil => exact ⟨MeasurableSet.empty,fun _ _ h => h.elim,by simp⟩
  | cons U L ih =>
    obtain ⟨hm,hI,hcov⟩ := ih (fun V hV => hL V (List.mem_cons_of_mem U hV))
    obtain ⟨hUm,hUI⟩ := hL U List.mem_cons_self
    let S := flat_MetabelianProof_PaletteCenters_centers edge L
    let T := U \ flat_MetabelianProof_PaletteCenters_close edge S
    change MeasurableSet (S ∪ T) ∧ flat_MetabelianProof_PaletteCenters_Independent edge (S ∪ T) ∧
      ∀ V ∈ U :: L, V ⊆ flat_MetabelianProof_PaletteCenters_close edge (S ∪ T)
    refine ⟨hm.union (hUm.diff (flat_MetabelianProof_PaletteCenters_close_measurable he hm)),?_,?_⟩
    · intro i x hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact hI i x hx hy
      · by_contra hn
        obtain ⟨j,hj⟩ := hs i x hn
        exact hy.2 ((flat_MetabelianProof_PaletteCenters_inClose edge S _).2 (Or.inr ⟨j,hj.symm ▸ hx⟩))
      · exact (hx.2 ((flat_MetabelianProof_PaletteCenters_inClose edge S _).2 (Or.inr ⟨i,hy⟩))).elim
      · exact hUI i x hx.1 hy.1
    · intro V hV x hx
      rcases List.mem_cons.mp hV with rfl|hV
      · by_cases h : x ∈ flat_MetabelianProof_PaletteCenters_close edge S
        · exact flat_MetabelianProof_PaletteCenters_close_mono edge Set.subset_union_left h
        · exact (flat_MetabelianProof_PaletteCenters_inClose edge _ _).2 (Or.inl (Or.inr ⟨hx,h⟩))
      · exact flat_MetabelianProof_PaletteCenters_close_mono edge Set.subset_union_left (hcov _ hV hx)

/-- Choose a Borel center at each vertex, either the vertex itself or one of
its listed neighbors. Distinct centers are never neighbors. -/
theorem exists_measurable_center_map [MeasurableSpace X] [StandardBorelSpace X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) (hs : Symmetric edge) :
    ∃ c : X → X, Measurable c ∧
      (∀ x, c x = x ∨ ∃ i, edge i x = c x) ∧
      ∀ x y i, edge i (c x) = c y → c x = c y := by
  classical
  obtain ⟨q,hq,hPr⟩ := exists_borel_greedy_coloring edge he hs
  let U (i : Fin (d+1)) : Set X := {x | q x = i}
  let L := List.ofFn U
  let S := flat_MetabelianProof_PaletteCenters_centers edge L
  have hUs (V : Set X) (hV : V ∈ L) : MeasurableSet V ∧ flat_MetabelianProof_PaletteCenters_Independent edge V := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hV
    refine ⟨hq (measurableSet_singleton _),fun j x hx hy => ?_⟩
    by_contra hn
    exact hPr j x hn (hx.trans hy.symm)
  obtain ⟨hSm,hSI,hcov⟩ := flat_MetabelianProof_PaletteCenters_centers_spec he hs L hUs
  let defaultMoves (k : ℕ) (x : X) := if hk : k < d then edge ⟨k,hk⟩ x else x
  have hMeas (k : ℕ) : Measurable (defaultMoves k) := by
    by_cases hk : k < d
    · simpa [defaultMoves,hk] using he ⟨k,hk⟩
    · rw [show defaultMoves k = (id : X → X) from funext (fun _ => dif_neg hk)]
      exact measurable_id
  have hex (x : X) : ∃ k, defaultMoves k x ∈ S := by
    have h : x ∈ flat_MetabelianProof_PaletteCenters_close edge S := hcov (U (q x)) (List.mem_ofFn.mpr ⟨q x,rfl⟩) rfl
    rcases (flat_MetabelianProof_PaletteCenters_inClose edge S x).mp h with h|⟨i,h⟩
    · exact ⟨d,by simpa [defaultMoves] using h⟩
    · exact ⟨i.val,by simpa [defaultMoves,i.isLt] using h⟩
  let c (x : X) := defaultMoves (Nat.find (hex x)) x
  refine ⟨c,Measurable.find hMeas (fun k => hMeas k hSm) hex,?_,?_⟩
  · intro x
    by_cases hlt : Nat.find (hex x) < d
    · exact Or.inr ⟨⟨_,hlt⟩,by simp only [c,defaultMoves,dif_pos hlt]⟩
    · exact Or.inl (by simp only [c,defaultMoves,dif_neg hlt])
  · intro x y i heq
    have hx : c x ∈ S := Nat.find_spec (hex x)
    have hy : c y ∈ S := Nat.find_spec (hex y)
    exact (hSI i _ hx (heq ▸ hy)).symm.trans heq

end LocalHirschHyperfinite.FiniteNeighborColoring

namespace MetabelianHyperfinite

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- For a finite symmetric set of moves, choose a Borel separated net even if
the action has stabilizers. A move fixing its input imposes no constraint. -/
theorem exists_measurable_move_centers (B : Finset G) (h1 : 1 ∈ B)
    (hInv : ∀ g ∈ B, g⁻¹ ∈ B) :
    ∃ c : X → X, Measurable c ∧
      (∀ x, moveRel (B : Set G) x (c x)) ∧
      ∀ (x y : X), moveRel (B : Set G) (c x) (c y) → c x = c y := by
  classical
  let e : Fin B.card ≃ B := Fintype.equivFinOfCardEq (Fintype.card_coe B) |>.symm
  let edge (i : Fin B.card) (x : X) := (e i).val • x
  have hInvEdge : Symmetric edge := by
    intro i x _
    let g : G := (e i).val
    let j := e.symm ⟨g⁻¹,hInv g (e i).property⟩
    exact ⟨j,by change (e j).val • (g • x) = x; rw [e.apply_symm_apply]; exact inv_smul_smul _ _⟩
  obtain ⟨c,hc,hMove,hSep⟩ := exists_measurable_center_map edge
    (fun i => measurable_const_smul (e i).val) hInvEdge
  refine ⟨c,hc,?_,?_⟩
  · intro x
    rcases hMove x with hx|⟨i,hi⟩
    · exact ⟨1,h1,(one_smul G x).trans hx.symm⟩
    · exact ⟨(e i).val,(e i).property,hi⟩
  · rintro x y ⟨g,hg,heq⟩
    let i := e.symm ⟨g,hg⟩
    apply hSep x y i
    change (e i).val • c x = c y
    rwa [e.apply_symm_apply]

end MetabelianHyperfinite

end

/- Source: MetabelianProof.PaletteCompression -/
section

/- Adapted from the checked local Hirsch hyperfiniteness development. -/

set_option autoImplicit false

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X Y : Type*} {d : ℕ}

def follow (edge : Fin d → X → X) : List (Fin d) → X → X
  | [], x => x
  | a :: w, x => follow edge w (edge a x)

theorem follow_append (edge : Fin d → X → X) (a b : List (Fin d)) (x : X) :
    follow edge (a ++ b) x = follow edge b (follow edge a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (edge i x)

def AgreeOnBall {C : Type*} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → C) (f' : Y → C) (x : X) (y : Y) (r : ℕ) : Prop :=
  ∀ w : List (Fin d), w.length ≤ r → f (follow edge w x) = f' (follow edge' w y)

theorem AgreeOnBall.center {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r : ℕ}
    (h : AgreeOnBall edge edge' f f' x y r) : f x = f' y :=
  h [] (Nat.zero_le _)

theorem AgreeOnBall.mono {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r s : ℕ}
    (h : AgreeOnBall edge edge' f f' x y s) (hrs : r ≤ s) :
    AgreeOnBall edge edge' f f' x y r := fun w hw => h w (hw.trans hrs)

theorem AgreeOnBall.follow {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r s : ℕ}
    (h : AgreeOnBall edge edge' f f' x y s) (w : List (Fin d))
    (hw : w.length + r ≤ s) :
    AgreeOnBall edge edge' f f' (follow edge w x) (follow edge' w y) r := by
  intro v hv
  rw [← follow_append, ← follow_append]
  exact h (w ++ v) (by simpa using (Nat.add_le_add_left hv _).trans hw)

theorem greedyState_local (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → ℕ) (f' : Y → ℕ) (n : ℕ) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' f f' x y n) :
    greedyState edge f n x = greedyState edge' f' n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [greedyState, h.center]
    split
    · apply congrArg freshColor
      funext i
      apply ih
      exact h.follow [i] (by simp [Nat.add_comm])
    · exact ih _ _ (h.mono (Nat.le_succ _))

theorem greedyColor_local (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → ℕ) (f' : Y → ℕ) (M : ℕ) (x : X) (y : Y)
    (hx : f x < M) (h : AgreeOnBall edge edge' f f' x y M) :
    greedyColor edge f x = greedyColor edge' f' y := by
  unfold greedyColor
  rw [← h.center]
  exact greedyState_local edge edge' f f' (f x+1) x y (h.mono hx)

def binaryWidth (m : ℕ) := Nat.clog 2 m + 1

def bitPalette (d m : ℕ) := (binaryWidth m * 2)^d

private theorem flat_MetabelianProof_PaletteCompression_distinguish_bit {m : ℕ} {a b : Fin m} (hn : a ≠ b) :
    ∃ j : Fin (binaryWidth m), a.val.testBit j.val ≠ b.val.testBit j.val := by
  by_contra! he
  apply hn
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < binaryWidth m
  · exact he ⟨j,hj⟩
  · have hM : m ≤ 2^j := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp
      (by unfold binaryWidth at hj; omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hM),
      Nat.testBit_lt_two_pow (b.isLt.trans_le hM)]

noncomputable def bitPosition {m : ℕ} (a b : Fin m) : Fin (binaryWidth m) := by
  classical
  exact if hn : a ≠ b then (flat_MetabelianProof_PaletteCompression_distinguish_bit hn).choose else ⟨0,Nat.succ_pos _⟩

theorem bitPosition_works {m : ℕ} {a b : Fin m} (hn : a ≠ b) :
    a.val.testBit (bitPosition a b).val ≠ b.val.testBit (bitPosition a b).val := by
  classical
  unfold bitPosition
  rw [dif_pos hn]
  exact (flat_MetabelianProof_PaletteCompression_distinguish_bit hn).choose_spec

noncomputable def tupleCode (d m : ℕ) :
    (Fin d → Fin (binaryWidth m) × Bool) ≃ Fin (bitPalette d m) :=
  (Fintype.equivFin _).trans (finCongr (by simp [bitPalette,Fintype.card_prod]))

/-- A single recoloring step stores one distinguishing bit and its position per neighbor. -/
noncomputable def bitCompress {m : ℕ} (edge : Fin d → X → X) (q : X → Fin m)
    (x : X) : Fin (bitPalette d m) :=
  tupleCode d m (fun i =>
    let k := bitPosition (q x) (q (edge i x))
    (k,(q x).val.testBit k.val))

theorem bitCompress_proper {m : ℕ} (edge : Fin d → X → X)
    {q : X → Fin m} (h : Proper edge q) : Proper edge (bitCompress edge q) := by
  intro i x he heq
  have htuple := (tupleCode d m).injective heq
  have hi := congrFun htuple i
  have hIdx := congrArg Prod.fst hi
  have hVal := congrArg Prod.snd hi
  have hb := bitPosition_works (h i x he)
  change bitPosition (q x) (q (edge i x)) =
    bitPosition (q (edge i x)) (q (edge i (edge i x))) at hIdx
  change (q x).val.testBit (bitPosition (q x) (q (edge i x))).val =
    (q (edge i x)).val.testBit (bitPosition (q (edge i x)) (q (edge i (edge i x)))).val at hVal
  rw [← hIdx] at hVal
  exact hb hVal

theorem bitCompress_local {m : ℕ} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (q : X → Fin m) (q' : Y → Fin m) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' q q' x y 1) :
    bitCompress edge q x = bitCompress edge' q' y := by
  apply congrArg (tupleCode d m)
  funext i
  have hn := h [i] (by simp)
  change q (edge i x) = q' (edge' i y) at hn
  simp only [h.center,hn]

theorem agree_bitCompress {m r : ℕ} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {q : X → Fin m} {q' : Y → Fin m} {x : X} {y : Y}
    (h : AgreeOnBall edge edge' q q' x y (r+1)) :
    AgreeOnBall edge edge' (bitCompress edge q) (bitCompress edge' q') x y r :=
  fun w hw => bitCompress_local edge edge' q q' _ _
    (h.follow w (Nat.add_le_add_right hw 1))

def compressedRadius (d m : ℕ) := bitPalette d (bitPalette d (bitPalette d m)) + 3

/-- Three bit rounds followed by the finite greedy rule. -/
noncomputable def compress {m : ℕ} (edge : Fin d → X → X) (q : X → Fin m) :
    X → Fin (d+1) :=
  greedyColor edge fun x => (bitCompress edge (bitCompress edge (bitCompress edge q)) x).val

theorem compress_proper {m : ℕ} (edge : Fin d → X → X) (hs : Symmetric edge)
    {q : X → Fin m} (hq : Proper edge q) : Proper edge (compress edge q) := by
  apply greedyColor_proper edge hs
  intro i x hx he
  exact bitCompress_proper _ (bitCompress_proper _ (bitCompress_proper _ hq)) i x hx (Fin.ext he)

theorem compress_local {m : ℕ} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (q : X → Fin m) (q' : Y → Fin m) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' q q' x y (compressedRadius d m)) :
    compress edge q x = compress edge' q' y := by
  let q₃ := bitCompress edge (bitCompress edge (bitCompress edge q))
  let q₃' := bitCompress edge' (bitCompress edge' (bitCompress edge' q'))
  let M := bitPalette d (bitPalette d (bitPalette d m))
  have he : AgreeOnBall edge edge' q₃ q₃' x y M :=
    agree_bitCompress (agree_bitCompress (agree_bitCompress h))
  exact greedyColor_local edge edge' (fun z => (q₃ z).val) (fun z => (q₃' z).val) M x y
    (q₃ x).isLt (fun w hw => congrArg Fin.val (he w hw))

section MeasurableFamilies

variable {A : Type*} [MeasurableSpace A]

theorem bitCompress_measurable_family {m : ℕ} (edge : Fin d → X → X)
    {q : A → X → Fin m} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => bitCompress edge (q a) x) := by
  let f (p : Fin m × Fin m) := (bitPosition p.1 p.2,p.1.val.testBit (bitPosition p.1 p.2).val)
  have hf (i : Fin d) : Measurable (fun a => f (q a x,q a (edge i x))) :=
    (measurable_of_countable f).comp ((hq x).prodMk (hq (edge i x)))
  exact (measurable_of_countable (tupleCode d m)).comp (measurable_pi_lambda _ hf)

theorem greedyColor_measurable_family (edge : Fin d → X → X)
    {q : A → X → ℕ} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => greedyColor edge (q a) x) := by
  classical
  have hs (n : ℕ) (v : X) : Measurable (fun a => greedyState edge (q a) n v) := by
    induction n generalizing v with
    | zero => exact measurable_const
    | succ n ih =>
      have ht : Measurable (fun a i => greedyState edge (q a) n (edge i v)) :=
        measurable_pi_lambda _ (fun i => ih (edge i v))
      exact ((measurable_of_countable freshColor).comp ht).piecewise
        ((hq v) (measurableSet_singleton n)) (ih v)
  have hprod : Measurable (fun p : ℕ × A => greedyState edge (q p.2) (p.1+1) x) :=
    measurable_from_prod_countable_right (fun n => hs (n+1) x)
  exact hprod.comp ((hq x).prodMk measurable_id)

theorem compress_measurable_family {m : ℕ} (edge : Fin d → X → X)
    {q : A → X → Fin m} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => compress edge (q a) x) := by
  apply greedyColor_measurable_family edge _ x
  intro y
  exact (measurable_of_countable Fin.val).comp (bitCompress_measurable_family edge
    (bitCompress_measurable_family edge (bitCompress_measurable_family edge hq)) y)

end MeasurableFamilies

end LocalHirschHyperfinite.FiniteNeighborColoring

end

/- Source: MetabelianProof.PaletteDistinct -/
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d m : ℕ}

/-- Distinct colors visible from a vertex, excluding its own color. -/
def seenColors (q : Fin m) (other : Fin d → Fin m) : Finset (Fin m) :=
  (Finset.univ.image other).erase q

def paletteBound (B m : ℕ) : ℕ :=
  (1 + 2 * binaryWidth m)^B

private def flat_MetabelianProof_PaletteDistinct_feature (a b : Fin m) : Fin (binaryWidth m) × Bool :=
  let i := bitPosition a b
  (i,a.val.testBit i.val)

/-- Sort the distinct colors before filling in the bounded list of features. -/
private def flat_MetabelianProof_PaletteDistinct_packed (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (i : Fin B) :
    Option (Fin (binaryWidth m) × Bool) :=
  if h : i.val < S.card then
    some (flat_MetabelianProof_PaletteDistinct_feature a (S.orderEmbOfFin rfl ⟨i.val,h⟩))
  else none

private def flat_MetabelianProof_PaletteDistinct_packedEquiv (B m : ℕ) :
    (Fin B → Option (Fin (binaryWidth m) × Bool)) ≃ Fin (paletteBound B m) :=
  Fintype.equivFinOfCardEq (by simp [paletteBound,mul_comm,add_comm])

private theorem flat_MetabelianProof_PaletteDistinct_packed_of_mem (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (hS : S.card ≤ B)
    (b : Fin m) (hb : b ∈ S) : ∃ i, flat_MetabelianProof_PaletteDistinct_packed B a S i = some (flat_MetabelianProof_PaletteDistinct_feature a b) := by
  have hr : b ∈ Set.range (S.orderEmbOfFin rfl) := (S.range_orderEmbOfFin rfl).symm ▸ hb
  obtain ⟨i,hi⟩ := hr
  let j : Fin B := ⟨i.val,i.isLt.trans_le hS⟩
  refine ⟨j,?_⟩
  simp only [flat_MetabelianProof_PaletteDistinct_packed,j,dif_pos i.isLt]
  have hji : (⟨i.val,i.isLt⟩ : Fin S.card) = i := rfl
  rw [hji,hi]

private theorem flat_MetabelianProof_PaletteDistinct_packed_bit (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (i : Fin B)
    (r : Fin (binaryWidth m) × Bool) (h : flat_MetabelianProof_PaletteDistinct_packed B a S i = some r) :
    r.2 = a.val.testBit r.1.val := by
  unfold flat_MetabelianProof_PaletteDistinct_packed at h
  split at h
  · have he := Option.some.inj h
    rw [← he]
    rfl
  · cases h

/-- One Borel recoloring step, with a palette controlled by the number of
distinct neighboring colors at each vertex. -/
def reduceDistinct (B : ℕ) (edge : Fin d → X → X) (q : X → Fin m) (x : X) :
    Fin (paletteBound B m) :=
  flat_MetabelianProof_PaletteDistinct_packedEquiv B m (flat_MetabelianProof_PaletteDistinct_packed B (q x) (seenColors (q x) (fun i => q (edge i x))))

theorem reduceDistinct_proper (B : ℕ) (edge : Fin d → X → X) {q : X → Fin m}
    (hProper : Proper edge q)
    (hB : ∀ x, (seenColors (q x) (fun i => q (edge i x))).card ≤ B) :
    Proper edge (reduceDistinct B edge q) := by
  intro i x hi he
  let y := edge i x
  have hn : q x ≠ q y := hProper i x hi
  have hmem : q y ∈ seenColors (q x) (fun j => q (edge j x)) := by
    refine Finset.mem_erase.mpr ⟨hn.symm,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j,hj⟩ := flat_MetabelianProof_PaletteDistinct_packed_of_mem B (q x)
    (seenColors (q x) (fun i => q (edge i x))) (hB x) (q y) hmem
  have h' := congrFun ((flat_MetabelianProof_PaletteDistinct_packedEquiv B m).injective he) j
  change flat_MetabelianProof_PaletteDistinct_packed B (q x) _ j = flat_MetabelianProof_PaletteDistinct_packed B (q y) _ j at h'
  have hbit := flat_MetabelianProof_PaletteDistinct_packed_bit B (q y) _ j _ (h'.symm.trans hj)
  exact bitPosition_works hn (by simpa only [flat_MetabelianProof_PaletteDistinct_feature] using hbit)

theorem reduceDistinct_measurable [MeasurableSpace X] (B : ℕ) (edge : Fin d → X → X)
    (he : ∀ i, Measurable (edge i)) {q : X → Fin m} (hq : Measurable q) :
    Measurable (reduceDistinct B edge q) := by
  let f (u : Fin m × (Fin d → Fin m)) :=
    flat_MetabelianProof_PaletteDistinct_packedEquiv B m (flat_MetabelianProof_PaletteDistinct_packed B u.1 (seenColors u.1 u.2))
  have hu : Measurable (fun x i => q (edge i x)) :=
    measurable_pi_lambda _ (fun i => hq.comp (he i))
  change Measurable (fun x => f (q x,fun i => q (edge i x)))
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp (hq.prodMk hu)

end LocalHirschHyperfinite.FiniteNeighborColoring

end

/- Source: MetabelianProof.PaletteLattice -/
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteBox

open PaletteWord
open scoped IsMulCommutative

variable {G : Type*} [Group G] (A : Subgroup G) [IsMulCommutative A]
  (L : ProperIntegerLength G)

abbrev Index (R : ℕ) := ↥(generators A L R)

def letter (R : ℕ) (i : Index A L R) : A :=
  ⟨i.val,((mem_generators A L R i.val).mp i.property).1⟩

/-- The image in the ambient group of an integer coordinate box on the
horizontal generators. The map need not be injective. -/
def ambient (R r : ℕ) : Finset G :=
  (box (letter A L R) r).map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_ambient {R r : ℕ} {g : G} :
    g ∈ ambient A L R r ↔ ∃ a : A, a ∈ box (letter A L R) r ∧ (a : G) = g :=
  Finset.mem_map

theorem ambient_one (R r : ℕ) : 1 ∈ ambient A L R r :=
  (mem_ambient A L).mpr ⟨1,box_one _ _,rfl⟩

theorem ambient_inv {R r : ℕ} {g : G} (hg : g ∈ ambient A L R r) :
    g⁻¹ ∈ ambient A L R r := by
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a⁻¹,box_inv _ ha,rfl⟩

theorem ambient_mul {R r s : ℕ} {g h : G} (hg : g ∈ ambient A L R r)
    (hh : h ∈ ambient A L R s) : g*h ∈ ambient A L R (r+s) := by
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  obtain ⟨b,hb,rfl⟩ := (mem_ambient A L).mp hh
  exact (mem_ambient A L).mpr ⟨a*b,box_mul _ ha hb,rfl⟩

theorem ambient_mono {R r s : ℕ} (hrs : r ≤ s) :
    ambient A L R r ⊆ ambient A L R s := by
  intro g hg
  obtain ⟨a,ha,hg⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a,box_mono _ hrs ha,hg⟩

theorem ambient_mem_subgroup {R r : ℕ} {g : G} (hg : g ∈ ambient A L R r) : g ∈ A := by
  obtain ⟨a,_,rfl⟩ := (mem_ambient A L).mp hg
  exact a.property

theorem ambient_card (R r : ℕ) : (ambient A L R r).card ≤ (2*r+1) ^ (generators A L R).card := by
  rw [ambient, Finset.card_map]
  simpa only [Index,Fintype.card_coe] using box_card (letter A L R) r

theorem word_into_ambient {R r : ℕ} {g : G} (hg : IsWord (generators A L R) r g) :
    g ∈ ambient A L R r := by
  obtain ⟨w,hw,hA,rfl⟩ := hg
  apply ambient_mono A L hw
  clear hw
  induction w with
  | nil => exact ambient_one A L R 0
  | cons a w ih =>
    let i : Index A L R := ⟨a,hA a List.mem_cons_self⟩
    have ha : a ∈ ambient A L R 1 :=
      (mem_ambient A L).mpr ⟨letter A L R i,box_single _ i,rfl⟩
    simpa only [List.prod_cons,List.length_cons, Nat.add_comm 1 w.length] using
      ambient_mul A L ha (ih fun b hb => hA b (List.mem_cons_of_mem a hb))

theorem ambient_generators_mono {R T r : ℕ} (hRT : R ≤ T) {g : G}
    (hg : g ∈ ambient A L R r) : g ∈ ambient A L T r := by
  let e : Index A L R ↪ Index A L T :=
    ⟨fun i => ⟨i.val,generators_mono A L hRT i.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun j : Index A L T => j.val) h)⟩
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a,box_map e (MonoidHom.id A) (fun i => Subtype.ext rfl) ha,rfl⟩

theorem ambient_conj [A.Normal] {R T r : ℕ} (s : G)
    (hRT : R + 2 * L.len s ≤ T) {g : G} (hg : g ∈ ambient A L R r) :
    s*g*s⁻¹ ∈ ambient A L T r := by
  let e : Index A L R ↪ Index A L T :=
    ⟨fun i => ⟨s*i.val*s⁻¹,generators_mono A L hRT (generators_conj A L R s i.property)⟩,
      fun _ _ h => Subtype.ext ((MulAut.conj s).injective (congrArg Subtype.val h))⟩
  let f : A →* A := (MulAut.conjNormal s).toMonoidHom
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  have hfe (i : Index A L R) : letter A L T (e i) = f (letter A L R i) := by
    apply Subtype.ext
    exact (MulAut.conjNormal_apply (H := A) s (letter A L R i)).symm
  exact (mem_ambient A L).mpr ⟨f a,box_map e f hfe ha,MulAut.conjNormal_apply (H := A) s a⟩

private def flat_MetabelianProof_PaletteLattice_code (u : ℕ) (z : ℤ) : ℤ :=
  (z + 4*(u : ℤ)) / (2*(u : ℤ)+1)

private theorem flat_MetabelianProof_PaletteLattice_code_bounds (u : ℕ) {z : ℤ} (h₁ : -(4*u : ℕ) ≤ z)
    (h₂ : z ≤ (4*u : ℕ)) : 0 ≤ flat_MetabelianProof_PaletteLattice_code u z ∧ flat_MetabelianProof_PaletteLattice_code u z < 4 := by
  have h₀ : 0 < 2*(u : ℤ)+1 := by omega
  refine ⟨Int.ediv_nonneg (by omega) h₀.le,(Int.ediv_lt_iff_lt_mul h₀).2 (by omega)⟩

private theorem flat_MetabelianProof_PaletteLattice_code_eq_diff (u : ℕ) {z w : ℤ} (h : flat_MetabelianProof_PaletteLattice_code u z = flat_MetabelianProof_PaletteLattice_code u w) :
    -((2*u : ℕ) : ℤ) ≤ z-w ∧ z-w ≤ ((2*u : ℕ) : ℤ) := by
  let a := z + 4*(u : ℤ)
  let b := w + 4*(u : ℤ)
  let m := 2*(u : ℤ)+1
  have hm : 0 < m := by dsimp [m]; omega
  change a / m = b / m at h
  have ha := Int.emod_add_mul_ediv a m
  have hb := Int.emod_add_mul_ediv b m
  rw [h] at ha
  have hab : a - b = a % m - b % m := by omega
  have ha0 := Int.emod_nonneg a hm.ne.symm
  have hb0 := Int.emod_nonneg b hm.ne.symm
  have ha1 := Int.emod_lt_of_pos a hm
  have hb1 := Int.emod_lt_of_pos b hm
  dsimp only [m,a,b] at hab ha0 hb0 ha1 hb1
  omega

variable {X : Type*} [MulAction G X]

/-- Separated points in a fourfold horizontal box inject into independently
chosen integer bins. The proof works on every action, including nonfree ones. -/
theorem card_of_separated (R u : ℕ) (x : X) (D : Finset X)
    (hD : ∀ y ∈ D, moveRel (ambient A L R (4*u) : Set G) x y)
    (hSep : ∀ y ∈ D, ∀ z ∈ D, moveRel (ambient A L R (2*u) : Set G) y z → y = z) :
    D.card ≤ 4 ^ (generators A L R).card := by
  classical
  have hlift (y : D) : ∃ v : Index A L R → ℤ,
      (∀ i, -((4*u : ℕ) : ℤ) ≤ v i ∧ v i ≤ ((4*u : ℕ) : ℤ)) ∧
      ((eval (letter A L R) v : A) : G) • x = y.val := by
    obtain ⟨g,hg,he⟩ := hD y.val y.property
    obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
    obtain ⟨v,hv,rfl⟩ := mem_box.mp ha
    exact ⟨v,hv,he⟩
  choose v hv hEq using hlift
  let bin (y : D) (i : Index A L R) : Fin 4 :=
    ⟨(flat_MetabelianProof_PaletteLattice_code u (v y i)).toNat, by
      have hc := flat_MetabelianProof_PaletteLattice_code_bounds u (hv y i).1 (hv y i).2
      omega⟩
  have hinj : Function.Injective bin := by
    intro y z h
    have hd (i : Index A L R) :
        -((2*u : ℕ) : ℤ) ≤ v z i - v y i ∧ v z i - v y i ≤ ((2*u : ℕ) : ℤ) := by
      have hnat : (flat_MetabelianProof_PaletteLattice_code u (v y i)).toNat = (flat_MetabelianProof_PaletteLattice_code u (v z i)).toNat :=
        congrArg Fin.val (congrFun h i)
      have h₁ := (flat_MetabelianProof_PaletteLattice_code_bounds u (hv y i).1 (hv y i).2).1
      have h₂ := (flat_MetabelianProof_PaletteLattice_code_bounds u (hv z i).1 (hv z i).2).1
      have heq : flat_MetabelianProof_PaletteLattice_code u (v z i) = flat_MetabelianProof_PaletteLattice_code u (v y i) := by omega
      exact flat_MetabelianProof_PaletteLattice_code_eq_diff u heq
    apply Subtype.ext
    apply hSep y.val y.property z.val z.property
    let a := eval (letter A L R) (v z - v y)
    have ha : a ∈ box (letter A L R) (2*u) := mem_box.mpr ⟨_,hd,rfl⟩
    refine ⟨a,(mem_ambient A L).mpr ⟨a,ha,rfl⟩,?_⟩
    rw [←hEq y,←mul_smul,←hEq z]
    have he : a * eval (letter A L R) (v y) = eval (letter A L R) (v z) := by
      unfold a
      rw [sub_eq_add_neg, eval_add, eval_neg, inv_mul_cancel_right]
    exact congrArg (fun t : A => (t : G) • x) he
  have hcard := Fintype.card_le_of_injective bin hinj
  simpa only [Index,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using hcard

end MetabelianHyperfinite.PaletteBox

end

/- Source: MetabelianProof.PaletteStep -/
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteStep

open LocalHirschHyperfinite.FiniteNeighborColoring
open PaletteBox
open scoped Pointwise

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  (A : Subgroup G) [IsMulCommutative A] (L : ProperIntegerLength G) (S : Finset G)

def moves (R u : ℕ) : Finset G := by
  classical
  exact ambient A L R u * S * ambient A L R u

theorem moves_mem {R u : ℕ} {g : G} :
    g ∈ moves A L S R u ↔
      ∃ (a b s : G), a ∈ ambient A L R u ∧ b ∈ ambient A L R u ∧ s ∈ S ∧ b*s*a = g := by
  classical
  constructor
  · intro h
    obtain ⟨t,ht,a,ha,rfl⟩ := Finset.mem_mul.mp h
    obtain ⟨b,hb,s,hs,rfl⟩ := Finset.mem_mul.mp ht
    exact ⟨a,b,s,ha,hb,hs,rfl⟩
  · rintro ⟨a,b,s,ha,hb,hs,rfl⟩
    exact Finset.mem_mul.mpr ⟨b*s,Finset.mem_mul.mpr ⟨b,hb,s,hs,rfl⟩,a,ha,rfl⟩

theorem moves_inv (hS : ∀ s ∈ S, s⁻¹ ∈ S) {R u : ℕ} {g : G}
    (hg : g ∈ moves A L S R u) : g⁻¹ ∈ moves A L S R u := by
  obtain ⟨a,b,s,ha,hb,hs,rfl⟩ := (moves_mem A L S).mp hg
  exact (moves_mem A L S).mpr ⟨b⁻¹,a⁻¹,s⁻¹,ambient_inv A L hb,ambient_inv A L ha,hS s hs,
    by simp [mul_assoc]⟩

theorem moves_card (R u : ℕ) :
    (moves A L S R u).card ≤ S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card) := by
  classical
  let B := ambient A L R u
  let d := (PaletteWord.generators A L R).card
  let k := (2*u+1)^d
  have hB : B.card ≤ k := ambient_card A L R u
  calc
    (moves A L S R u).card ≤ (B*S).card * B.card := Finset.card_mul_le
    _ ≤ (B.card*S.card) * B.card :=
      Nat.mul_le_mul_right _ Finset.card_mul_le
    _ ≤ (k*S.card) * k := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) hB
    _ = S.card*(2*u+1)^(2*d) := by
      rw [mul_comm 2 d, pow_mul]
      simp only [pow_two,k]
      ac_rfl

private theorem flat_MetabelianProof_PaletteStep_orbitRel_symm {x y : X} (hxy : moveRel (A : Set G) x y) :
    moveRel (A : Set G) y x := by
  obtain ⟨a,ha,rfl⟩ := hxy
  exact ⟨a⁻¹,A.inv_mem ha,inv_smul_smul _ _⟩

private theorem flat_MetabelianProof_PaletteStep_orbitRel_trans {x y z : X} (hxy : moveRel (A : Set G) x y)
    (hyz : moveRel (A : Set G) y z) : moveRel (A : Set G) x z := by
  obtain ⟨a,ha,rfl⟩ := hxy
  obtain ⟨b,hb,rfl⟩ := hyz
  exact ⟨b*a,A.mul_mem hb ha,mul_smul _ _ _⟩

private theorem flat_MetabelianProof_PaletteStep_orbitRel_refl (x : X) : moveRel (A : Set G) x x :=
  ⟨1,A.one_mem,one_smul _ _⟩

private theorem flat_MetabelianProof_PaletteStep_measurable_horizontal (g : G) :
    MeasurableSet {x : X | moveRel (A : Set G) x (g • x)} := by
  have h : {x : X | moveRel (A : Set G) x (g • x)} =
      ⋃ a : A, {x : X | (a : G) • x = g • x} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,moveRel]
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨⟨a,ha⟩,he⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,a.property,ha⟩
  rw [h]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun (measurable_const_smul _) (measurable_const_smul _)

def enumeration (R u : ℕ) : Fin (moves A L S R u).card ≃ ↥(moves A L S R u) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (moves A L S R u))).symm

/-- The box-move graph, ignoring all moves within a horizontal orbit. -/
def edge (R u : ℕ) (i : Fin (moves A L S R u).card) (x : X) : X := by
  classical
  let g := (enumeration A L S R u i).val
  exact if moveRel (A : Set G) x (g • x) then x else g • x

theorem edge_measurable (R u : ℕ) (i : Fin (moves A L S R u).card) :
    Measurable (edge (X := X) A L S R u i) := by
  classical
  exact (measurable_id : Measurable (id : X → X)).piecewise
    (flat_MetabelianProof_PaletteStep_measurable_horizontal A _) (measurable_const_smul _)

theorem edge_symm (hS : ∀ s ∈ S, s⁻¹ ∈ S) (R u : ℕ) :
    Symmetric (edge (X := X) A L S R u) := by
  classical
  intro i x h
  let e := enumeration A L S R u
  let g := (e i).val
  have hg : g ∈ moves A L S R u := (e i).property
  have hbad : ¬ moveRel (A : Set G) x (g • x) := by
    intro h'
    exact h (by change (if moveRel (A : Set G) x (g • x) then x else g • x) = x
                rw [if_pos h'])
  let j := e.symm ⟨g⁻¹,moves_inv A L S hS hg⟩
  refine ⟨j,?_⟩
  have hxy : edge A L S R u i x = g • x := by
    change (if moveRel (A : Set G) x (g • x) then x else g • x) = g • x
    rw [if_neg hbad]
  have hj : (e j).val = g⁻¹ := congrArg Subtype.val (e.apply_symm_apply _)
  have hbad' : ¬ moveRel (A : Set G) (g • x) (g⁻¹ • (g • x)) := by
    intro h'
    rw [inv_smul_smul] at h'
    exact hbad (flat_MetabelianProof_PaletteStep_orbitRel_symm A h')
  rw [hxy]
  change (if moveRel (A : Set G) (g • x) ((e j).val • (g • x)) then g • x
    else (e j).val • (g • x)) = x
  rw [hj,if_neg hbad',inv_smul_smul]

/-- Existence of a measurable finite coloring of the box-move graph. -/
def HasColor (R u p : ℕ) : Prop :=
  ∃ c : X → Fin p, Measurable c ∧
    ∀ (x : X) (g : G), g ∈ moves A L S R u →
      ¬ moveRel (A : Set G) x (g • x) → c x ≠ c (g • x)

theorem proper_iff (R u p : ℕ) (c : X → Fin p) :
    Proper (edge A L S R u) c ↔
      ∀ (x : X) (g : G), g ∈ moves A L S R u →
        ¬ moveRel (A : Set G) x (g • x) → c x ≠ c (g • x) := by
  classical
  constructor
  · intro hp x g hg hi
    let e := enumeration A L S R u
    let i := e.symm ⟨g,hg⟩
    have hh : edge A L S R u i x = g • x := by
      change (if moveRel (A : Set G) x ((e i).val • x) then x else (e i).val • x) = g • x
      rw [show (e i).val = g from congrArg Subtype.val (e.apply_symm_apply _),if_neg hi]
    have hx : g • x ≠ x := fun he => hi (he.symm ▸ flat_MetabelianProof_PaletteStep_orbitRel_refl A x)
    exact hh ▸ hp i x (hh.symm ▸ hx)
  · intro hp i x hi
    let g := (enumeration A L S R u i).val
    have hg : g ∈ moves A L S R u := (enumeration A L S R u i).property
    have hbad : ¬ moveRel (A : Set G) x (g • x) := by
      intro h
      exact hi (by change (if moveRel (A : Set G) x (g • x) then x else g • x) = x; rw [if_pos h])
    change c x ≠ c (if moveRel (A : Set G) x (g • x) then x else g • x)
    rw [if_neg hbad]
    exact hp x g hg hbad

theorem colors_mono {R u p p' : ℕ} (hpp' : p ≤ p') :
    HasColor (X := X) A L S R u p → HasColor (X := X) A L S R u p' := by
  rintro ⟨c,hm,hc⟩
  refine ⟨fun x => (c x).castLE hpp', (measurable_of_countable (Fin.castLE hpp')).comp hm,?_⟩
  exact fun x g hg hx he => hc x g hg hx (Fin.ext (congrArg (fun i : Fin p' => i.val) he))

theorem colors_start (hS : ∀ s ∈ S, s⁻¹ ∈ S) (R u : ℕ) :
    HasColor (X := X) A L S R u
      (1 + S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card)) := by
  obtain ⟨c,hm,hc⟩ := exists_borel_greedy_coloring (edge (X := X) A L S R u)
    (edge_measurable (X := X) A L S R u) (edge_symm (X := X) A L S hS R u)
  have hcard : (moves A L S R u).card + 1 ≤
      1 + S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card) := by
    have := moves_card A L S R u
    omega
  exact colors_mono A L S hcard ⟨c,hm,(proper_iff A L S _ _ _ c).mp hc⟩

private theorem flat_MetabelianProof_PaletteStep_horizontal_of_ambient {R u : ℕ} {x y : X}
    (h : moveRel (ambient A L R u : Set G) x y) : moveRel (A : Set G) x y := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,ambient_mem_subgroup A L hg,he⟩

variable [A.Normal]

private theorem flat_MetabelianProof_PaletteStep_centers_proper {R T u p : ℕ}
    (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T)
    {c : X → X} (hc : ∀ x, moveRel (ambient A L T (2*u) : Set G) x (c x))
    {q : X → Fin p}
    (hq : ∀ (x : X) (g : G), g ∈ moves A L S T (4*u) →
      ¬ moveRel (A : Set G) x (g • x) → q x ≠ q (g • x)) :
    Proper (edge A L S R u) (fun x => q (c x)) := by
  apply (proper_iff A L S R u p _).mpr
  intro x g hg hbad
  obtain ⟨a,b,s,ha,hb,hs,rfl⟩ := (moves_mem A L S).mp hg
  let y : X := (b*s*a) • x
  obtain ⟨tx,htx,hcx⟩ := hc x
  obtain ⟨ty,hty,hcy⟩ := hc y
  have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s hs)
  have ha' := ambient_generators_mono A L hRT ha
  have hb' := ambient_generators_mono A L hRT hb
  let g' := (ty*b)*s*(a*tx⁻¹)
  have hcard₁ : u+2*u ≤ 4*u := by omega
  have hcard₂ : 2*u+u ≤ 4*u := by omega
  have hg' : g' ∈ moves A L S T (4*u) :=
    (moves_mem A L S).mpr ⟨a*tx⁻¹,ty*b,s,
      ambient_mono A L hcard₁ (ambient_mul A L ha' (ambient_inv A L htx)),
      ambient_mono A L hcard₂ (ambient_mul A L hty hb'),hs,rfl⟩
  have hcy' : g' • c x = c y := by
    calc
      g' • c x = g' • (tx • x) := congrArg (fun z : X => g' • z) hcx.symm
      _ = (g' * tx) • x := (mul_smul _ _ _).symm
      _ = ty • y := by simp [g',y,mul_assoc,mul_smul]
      _ = c y := hcy
  have hbad' : ¬ moveRel (A : Set G) (c x) (g' • c x) := by
    rw [hcy']
    intro h
    exact hbad (flat_MetabelianProof_PaletteStep_orbitRel_trans A (flat_MetabelianProof_PaletteStep_horizontal_of_ambient A L (hc x))
      (flat_MetabelianProof_PaletteStep_orbitRel_trans A h (flat_MetabelianProof_PaletteStep_orbitRel_symm A (flat_MetabelianProof_PaletteStep_horizontal_of_ambient A L (hc y)))))
  change q (c x) ≠ q (c y)
  rw [← hcy']
  exact hq _ _ hg' hbad'

private theorem flat_MetabelianProof_PaletteStep_centers_card {R T u p : ℕ}
    (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T)
    {c : X → X} (hc : ∀ x, moveRel (ambient A L T (2*u) : Set G) x (c x))
    (hSep : ∀ x y, moveRel (ambient A L T (2*u) : Set G) (c x) (c y) → c x = c y)
    (q : X → Fin p) (x : X) :
    (seenColors (q (c x)) (fun i => q (c (edge A L S R u i x)))).card
      ≤ S.card * 4^(PaletteWord.generators A L T).card := by
  classical
  let near (s : G) : Finset X :=
    ((ambient A L T (4*u)).image (fun g => g • (s • x))).filter (fun y => y ∈ Set.range c)
  have hnear (s : G) : (near s).card ≤ 4^(PaletteWord.generators A L T).card := by
    apply card_of_separated A L T u (s • x)
    · intro y hy
      obtain ⟨hy,_⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_image.mp hy
    · intro y hy z hz h
      obtain ⟨v,rfl⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨w,rfl⟩ := (Finset.mem_filter.mp hz).2
      exact hSep v w h
  let all := S.biUnion near
  have hAll : all.card ≤ S.card * 4^(PaletteWord.generators A L T).card := by
    calc
      _ ≤ ∑ s ∈ S, (near s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, 4^(PaletteWord.generators A L T).card :=
        Finset.sum_le_sum fun s _ => hnear s
      _ = _ := by simp
  apply (Finset.card_le_card (t := all.image q) ?_).trans (Finset.card_image_le.trans hAll)
  intro t ht
  obtain ⟨hne,hcol⟩ := Finset.mem_erase.mp ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hcol
  let g := (enumeration A L S R u i).val
  by_cases h : moveRel (A : Set G) x (g • x)
  · have he : edge A L S R u i x = x := by
      change (if moveRel (A : Set G) x (g • x) then x else g • x) = x
      rw [if_pos h]
    exact (hne (congrArg (q ∘ c) he)).elim
  · have he : edge A L S R u i x = g • x := by
      change (if moveRel (A : Set G) x (g • x) then x else g • x) = g • x
      rw [if_neg h]
    rw [he]
    have hg : g ∈ moves A L S R u := (enumeration A L S R u i).property
    obtain ⟨a,b,s,ha,hb,hs,heq⟩ := (moves_mem A L S).mp hg
    have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s hs)
    have hb' := ambient_generators_mono A L hRT hb
    have ha' := ambient_conj A L s (hT s hs) ha
    obtain ⟨d,hd,hdEq⟩ := hc (g • x)
    have hm : 2*u+u+u = 4*u := by omega
    have hmove : d*b*(s*a*s⁻¹) ∈ ambient A L T (4*u) := by
      rw [←hm]
      exact ambient_mul A L (ambient_mul A L hd hb') ha'
    refine Finset.mem_image.mpr ⟨c (g • x),Finset.mem_biUnion.mpr ⟨s,hs,?_⟩,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d*b*(s*a*s⁻¹),hmove,?_⟩,⟨_,rfl⟩⟩
    rw [←hdEq,←heq]
    simp [mul_smul,mul_assoc]

/-- One center pullback and one finite palette reduction. -/
theorem colors_step {R T u p : ℕ} (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T) :
    HasColor (X := X) A L S T (4*u) p →
    HasColor (X := X) A L S R u (paletteBound (S.card * 4^(PaletteWord.generators A L T).card) p) := by
  rintro ⟨q,hqm,hq⟩
  obtain ⟨c,hcm,hc,hSep⟩ := exists_measurable_move_centers (X := X) (ambient A L T (2*u))
    (ambient_one A L _ _) (fun _ => ambient_inv A L)
  let B := S.card * 4^(PaletteWord.generators A L T).card
  let k := reduceDistinct B (edge A L S R u) (q ∘ c)
  have hProp : Proper (edge A L S R u) (q ∘ c) :=
    flat_MetabelianProof_PaletteStep_centers_proper A L S hT hc hq
  have hCard := flat_MetabelianProof_PaletteStep_centers_card A L S hT hc hSep q
  exact ⟨k,reduceDistinct_measurable B _ (edge_measurable A L S R u) (hqm.comp hcm),
    (proper_iff A L S _ _ _ k).mp (reduceDistinct_proper B _ hProp hCard)⟩

end MetabelianHyperfinite.PaletteStep

end

/- Source: MetabelianProof.PaletteScale -/
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteScale

open LocalHirschHyperfinite.FiniteNeighborColoring

def tripleExp (r : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ r))

def slope (K step S : ℕ) : ℕ := K*(step+1)+step+S+20

def palette (K step S R : ℕ) : ℕ := tripleExp (slope K step S * (R+1))

theorem palette_pos (K step S R : ℕ) : 1 ≤ palette K step S R := by
  unfold palette tripleExp
  exact Nat.one_le_pow _ _ (by decide)

private theorem flat_MetabelianProof_PaletteScale_two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem flat_MetabelianProof_PaletteScale_two_pow_pos (a : ℕ) : 1 ≤ (2 : ℕ)^a := Nat.one_le_pow _ _ (by decide)

private theorem flat_MetabelianProof_PaletteScale_le_two_pow (a : ℕ) : a ≤ (2 : ℕ)^a := a.lt_two_pow_self.le

private theorem flat_MetabelianProof_PaletteScale_add_exp_bound {a b c d : ℕ} (hc : c ≤ 2^a) (hd : d ≤ 2^b) :
    c+d ≤ (2 : ℕ)^(a+b+1) := by
  calc
    c+d ≤ 2^(a+b) + 2^(a+b) :=
      Nat.add_le_add (hc.trans (flat_MetabelianProof_PaletteScale_two_pow_le (by omega))) (hd.trans (flat_MetabelianProof_PaletteScale_two_pow_le (by omega)))
    _ = _ := by rw [pow_succ,mul_two]

private theorem flat_MetabelianProof_PaletteScale_square_le_exp {n : ℕ} (hn : 8 ≤ n) : n^2+2 ≤ (2 : ℕ)^(n-1) := by
  suffices h : ∀ j : ℕ, (j+8)^2+2 ≤ (2 : ℕ)^(j+7) by
    have hh : n-8+8 = n := by omega
    calc
      n^2+2 = (n-8+8)^2+2 := by rw [hh]
      _ ≤ 2^(n-8+7) := h (n-8)
      _ = _ := by congr 1; omega
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    have hnn : 0 ≤ (j : ℤ)^2 := sq_nonneg _
    have hj : (j+1+8)^2+2 ≤ 2*((j+8)^2+2) := by
      exact_mod_cast (show ((j : ℤ)+1+8)^2+2 ≤ 2*(((j : ℤ)+8)^2+2) by nlinarith)
    rw [show j.succ + 7 = j+7+1 by omega,pow_succ (2 : ℕ) (j+7)]
    exact hj.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (Nat.mul_comm _ _))

private theorem flat_MetabelianProof_PaletteScale_shifted_linear (R step : ℕ) : R+step+1 ≤ (step+1)*(R+1) := by
  rw [Nat.mul_succ,Nat.succ_mul]
  omega

private theorem flat_MetabelianProof_PaletteScale_slope_bound {K step S R : ℕ} :
    K*(R+step+1)+S+4 ≤ slope K step S * (R+1) := by
  calc
    K*(R+step+1)+S+4 ≤ (K*(step+1))*(R+1)+(S+4)*(R+1) := by
      rw [Nat.add_assoc]
      have hk := (Nat.mul_le_mul_left K (flat_MetabelianProof_PaletteScale_shifted_linear R step)).trans_eq (Nat.mul_assoc _ _ _).symm
      exact Nat.add_le_add hk (Nat.le_mul_of_pos_right _ (by omega))
    _ = (K*(step+1)+S+4)*(R+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold slope; omega)

private theorem flat_MetabelianProof_PaletteScale_slope_ge (K step S R : ℕ) :
    step+20 ≤ slope K step S*(R+1) := by
  exact (show step+20 ≤ slope K step S by unfold slope; omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))

private theorem flat_MetabelianProof_PaletteScale_degree_exp {K step S R d : ℕ} (hd : d ≤ K^(R+step+1)) :
    S * 4^d ≤ (2 : ℕ) ^ (2^(K*(R+step+1)+S+3)) := by
  let a := K*(R+step+1)
  have hdi : d ≤ (2 : ℕ)^a := by
    refine hd.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (flat_MetabelianProof_PaletteScale_le_two_pow K) _
  have hSd : S+2*d ≤ (2 : ℕ)^(a+S+3) := by
    have hg : 2*d ≤ (2 : ℕ)^(a+1) := by
      rw [pow_succ]
      exact (Nat.mul_le_mul_left 2 hdi).trans_eq (Nat.mul_comm _ _)
    exact (flat_MetabelianProof_PaletteScale_add_exp_bound (flat_MetabelianProof_PaletteScale_le_two_pow S) hg).trans (flat_MetabelianProof_PaletteScale_two_pow_le (by omega))
  calc
    S*4^d ≤ 2^S * (2 : ℕ)^(2*d) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (flat_MetabelianProof_PaletteScale_le_two_pow S)
    _ = 2^(S+2*d) := (pow_add _ _ _).symm
    _ ≤ _ := flat_MetabelianProof_PaletteScale_two_pow_le hSd

private theorem flat_MetabelianProof_PaletteScale_one_round_bound (d q : ℕ) :
    paletteBound d (tripleExp q) ≤ (2 : ℕ)^((2^q+3)*d) := by
  let a := (2 : ℕ)^q
  have hcl : Nat.clog 2 (tripleExp q) ≤ 2^a := Nat.clog_le_of_le_pow le_rfl
  have ha : 1 ≤ (2 : ℕ)^a := flat_MetabelianProof_PaletteScale_two_pow_pos _
  have hval : 1+2*binaryWidth (tripleExp q) ≤ (2 : ℕ)^(a+3) := by
    unfold binaryWidth
    rw [pow_add]
    have htwo : (2 : ℕ)^3 = 8 := by decide
    rw [htwo]
    omega
  unfold paletteBound
  rw [pow_mul]
  exact Nat.pow_le_pow_left hval _

/-- One palette reduction at the next ambient radius fits the previous palette. -/
theorem palette_step {K step S R d : ℕ} (hd : d ≤ K^(R+step+1)) :
    paletteBound (S*4^d) (palette K step S (R+step)) ≤ palette K step S R := by
  let C := slope K step S
  let q := C*(R+1)
  let t := C*(R+step+1)
  let a := K*(R+step+1)+S+3
  have hq' : step+20 ≤ q := flat_MetabelianProof_PaletteScale_slope_ge K step S R
  have hq : 8 ≤ q := by omega
  have hstep : step+1 ≤ q := by omega
  have hA : a+1 ≤ q := flat_MetabelianProof_PaletteScale_slope_bound
  have ht : t ≤ q^2 := by
    calc
      t ≤ C*((step+1)*(R+1)) := Nat.mul_le_mul_left _ (flat_MetabelianProof_PaletteScale_shifted_linear R step)
      _ = q*(step+1) := by unfold q; ring
      _ ≤ q*q := Nat.mul_le_mul_left _ hstep
      _ = q^2 := (pow_two _).symm
  have hsum : t+3+2^a ≤ (2 : ℕ)^q + 1 := by
    have hsq := flat_MetabelianProof_PaletteScale_square_le_exp hq
    have ha := flat_MetabelianProof_PaletteScale_two_pow_le (by omega : a ≤ q-1)
    have he : (2 : ℕ)^(q-1) + 2^(q-1) = 2^q := by
      calc
        _ = 2^(q-1+1) := by rw [pow_succ,mul_two]
        _ = _ := by congr 1
    omega
  have hadd : t+2+2^a ≤ (2 : ℕ)^q := by omega
  have hcoef : (2 : ℕ)^t+3 ≤ 2^(t+2) := by
    rw [pow_add]
    have h₀ := flat_MetabelianProof_PaletteScale_two_pow_pos t
    norm_num
    omega
  have he := flat_MetabelianProof_PaletteScale_degree_exp (S:=S) hd
  change paletteBound (S*4^d) (tripleExp t) ≤ tripleExp q
  apply (flat_MetabelianProof_PaletteScale_one_round_bound _ _).trans
  unfold tripleExp
  apply flat_MetabelianProof_PaletteScale_two_pow_le
  calc
    (2^t+3)*(S*4^d) ≤ (2 : ℕ)^(t+2)*2^(2^a) := Nat.mul_le_mul hcoef he
    _ = 2^(t+2+2^a) := (pow_add _ _ _).symm
    _ ≤ 2^(2^q) := flat_MetabelianProof_PaletteScale_two_pow_le hadd

theorem palette_start {K step S R d i M : ℕ} (hd : d ≤ K^(R+1)) (hi : i ≤ R) (hM : M ≤ 2^i) :
    1 + S*(2*(4^i*M)+1)^(2*d) ≤ palette K step S R := by
  let t := 4^i*M
  let c := (K+3)*(R+1)
  let q := slope K step S * (R+1)
  have ht : t ≤ (2 : ℕ)^(3*i) := by
    calc
      t ≤ 4^i*(2 : ℕ)^i := Nat.mul_le_mul_left _ hM
      _ = 2^(2*i+i) := by rw [pow_add,pow_mul]; norm_num
      _ = _ := by congr 1; omega
  have ht' : 2*t+1 ≤ (2 : ℕ)^(3*i+2) := by
    rw [pow_add]
    have hpos := flat_MetabelianProof_PaletteScale_two_pow_pos (3*i)
    norm_num
    omega
  have hD : d ≤ (2 : ℕ)^(K*(R+1)) := by
    refine hd.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (flat_MetabelianProof_PaletteScale_le_two_pow K) _
  have hi' : 3*i+2 ≤ (2 : ℕ)^(3*(R+1)) :=
    (show 3*i+2 ≤ 3*(R+1) by omega).trans (flat_MetabelianProof_PaletteScale_le_two_pow _)
  have he : (3*i+2)*(2*d) ≤ (2 : ℕ)^(c+1) := by
    calc
      _ ≤ 2^(3*(R+1)) * (2*(2 : ℕ)^(K*(R+1))) :=
        Nat.mul_le_mul hi' (Nat.mul_le_mul_left _ hD)
      _ = _ := by
        unfold c
        rw [show (K+3)*(R+1)+1 = 3*(R+1)+(K*(R+1)+1) by ring,pow_add,pow_succ,
          mul_comm (2^(K*(R+1))) 2]
  have hq : S+c+3 ≤ q := by
    calc
      S+c+3 ≤ c+(S+3)*(R+1) := by
        have h : S+3 ≤ (S+3)*(R+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      _ = ((K+3)+(S+3))*(R+1) := by unfold c; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        unfold slope
        have h : K ≤ K*(step+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
  have hpow : S+(3*i+2)*(2*d)+1 ≤ (2 : ℕ)^q := by
    have hh := flat_MetabelianProof_PaletteScale_add_exp_bound (flat_MetabelianProof_PaletteScale_le_two_pow S) he
    have h₁ : S+(3*i+2)*(2*d)+1 ≤ (2 : ℕ)^(S+c+3) := by
      rw [show S+c+3 = S+(c+1)+1+1 by omega,pow_succ,mul_two]
      have hp := flat_MetabelianProof_PaletteScale_two_pow_pos (S+(c+1)+1)
      omega
    exact h₁.trans (flat_MetabelianProof_PaletteScale_two_pow_le hq)
  have hBase : S*(2*t+1)^(2*d) ≤ (2 : ℕ)^(S+(3*i+2)*(2*d)) := by
    rw [pow_add,pow_mul (2 : ℕ) (3*i+2) (2*d)]
    exact Nat.mul_le_mul (flat_MetabelianProof_PaletteScale_le_two_pow S) (Nat.pow_le_pow_left ht' _)
  change 1 + S*(2*t+1)^(2*d) ≤ tripleExp q
  apply (le_trans ?_ (flat_MetabelianProof_PaletteScale_two_pow_le (hpow.trans (flat_MetabelianProof_PaletteScale_le_two_pow _))))
  rw [pow_succ,mul_two]
  have hp := flat_MetabelianProof_PaletteScale_two_pow_pos (S+(3*i+2)*(2*d))
  omega

theorem binaryTower_add_three (n : ℕ) : binaryTower (n+3) = tripleExp (binaryTower n) := rfl

private theorem flat_MetabelianProof_PaletteScale_binaryTower_pos (n : ℕ) : 1 ≤ binaryTower n := by
  cases n with
  | zero => decide
  | succ n => exact flat_MetabelianProof_PaletteScale_two_pow_pos _

private theorem flat_MetabelianProof_PaletteScale_binaryTower_mono : Monotone binaryTower := by
  apply monotone_nat_of_le_succ
  intro n
  exact flat_MetabelianProof_PaletteScale_le_two_pow _

private theorem flat_MetabelianProof_PaletteScale_binaryTower_ge (n : ℕ) : n+1 ≤ binaryTower n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact ih.trans_lt (binaryTower n).lt_two_pow_self

theorem logStar_spec (n : ℕ) : n ≤ binaryTower (logStar n) := by
  have h : {t : ℕ | n ≤ binaryTower t}.Nonempty :=
    ⟨n,Nat.le_trans (Nat.le_succ n) (flat_MetabelianProof_PaletteScale_binaryTower_ge n)⟩
  exact Nat.sInf_mem h

theorem logStar_le_of_le_tower {n k : ℕ} (h : n ≤ binaryTower k) : logStar n ≤ k :=
  Nat.sInf_le h

theorem logStar_mono : Monotone logStar :=
  fun _ b h => logStar_le_of_le_tower (h.trans (logStar_spec b))

private theorem flat_MetabelianProof_PaletteScale_two_mul_le_exp {n : ℕ} (hn : 1 ≤ n) : 2*n ≤ (2 : ℕ)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ,mul_two]
    omega

private theorem flat_MetabelianProof_PaletteScale_binaryTower_doubles (n c : ℕ) : (2 : ℕ)^c * binaryTower n ≤ binaryTower (n+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    calc
      _ = 2*(2^c * binaryTower n) := by rw [pow_succ]; ring
      _ ≤ 2*binaryTower (n+c) := Nat.mul_le_mul_left 2 ih
      _ ≤ _ := flat_MetabelianProof_PaletteScale_two_mul_le_exp (flat_MetabelianProof_PaletteScale_binaryTower_pos _)

theorem palette_logStar (K step S R : ℕ) :
    logStar (palette K step S R) ≤ (slope K step S+3)*(1+logStar (R+1)) := by
  let C := slope K step S
  let k := logStar (R+1)
  have hk : R+1 ≤ binaryTower k := logStar_spec _
  have hq : C*(R+1) ≤ binaryTower (k+C) := by
    calc
      _ ≤ (2 : ℕ)^C * binaryTower k := Nat.mul_le_mul (flat_MetabelianProof_PaletteScale_le_two_pow C) hk
      _ ≤ _ := flat_MetabelianProof_PaletteScale_binaryTower_doubles k C
  have hp : palette K step S R ≤ binaryTower (k+C+3) := by
    rw [binaryTower_add_three]
    exact flat_MetabelianProof_PaletteScale_two_pow_le (flat_MetabelianProof_PaletteScale_two_pow_le (flat_MetabelianProof_PaletteScale_two_pow_le hq))
  have h₁ := logStar_le_of_le_tower hp
  have hc : 1 ≤ C+3 := by omega
  have hh : k ≤ (C+3)*k := by
    simpa using Nat.mul_le_mul_right k hc
  calc
    _ ≤ k+C+3 := h₁
    _ ≤ (C+3)*(1+k) := by rw [Nat.mul_add,mul_one]; omega

end MetabelianHyperfinite.PaletteScale

end

/- Source: MetabelianProof.Palette -/
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite

open PaletteWord PaletteBox PaletteStep PaletteScale

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  (A : Subgroup G) [A.Normal] [IsMulCommutative A] (L : ProperIntegerLength G) (S : Finset G)

private theorem flat_MetabelianProof_Palette_hasColor_bounded
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (K step : ℕ) (hstep : 1 ≤ step)
    (hSlen : ∀ s ∈ S, 2*L.len s ≤ step)
    (hK : ∀ R, (generators A L R).card ≤ K^(R+1)) (R M : ℕ) :
    HasColor (X := X) A L S R M (palette K step S.card R) := by
  classical
  let r (i : ℕ) := R+i*step
  let u (i : ℕ) := 4^i*M
  let p (i : ℕ) := palette K step S.card (r i)
  have pull (i : ℕ) : HasColor (X := X) A L S (r i) (u i) (p i) →
      HasColor (X := X) A L S R M (palette K step S.card R) := by
    induction i with
    | zero =>
      intro h
      simpa only [r,u,p,Nat.zero_mul,add_zero,pow_zero,one_mul] using h
    | succ i ih =>
      intro h
      apply ih
      have hr : r (i+1) = r i + step := by simp [r,add_mul,Nat.add_assoc]
      have hu : u (i+1) = 4*u i := by simp [u,pow_succ,mul_left_comm,mul_comm]
      have hT (s : G) (hs : s ∈ S) : r i + 2*L.len s ≤ r (i+1) := by
        rw [hr]
        exact Nat.add_le_add_left (hSlen s hs) _
      have hLower := colors_step A L S hT (show HasColor (X := X) A L S (r (i+1)) (4*u i) (p (i+1)) by
        rwa [←hu])
      apply colors_mono A L S ?_ hLower
      have hcard := hK (r (i+1))
      rw [hr] at hcard
      simpa only [p,hr,Nat.add_assoc] using palette_step (S := S.card) hcard
  let i := M
  have hi : i ≤ r i := by
    have hmul := Nat.mul_le_mul_left i hstep
    simp only [mul_one] at hmul
    exact hmul.trans (Nat.le_add_left _ _)
  have hMi : M ≤ (2 : ℕ)^i := (Nat.lt_two_pow_self : M < 2^M).le
  have hcard := palette_start (S:=S.card) (step:=step) (hK (r i)) hi hMi
  exact pull i (colors_mono A L S hcard (colors_start A L S hS (r i) (u i)))

private theorem flat_MetabelianProof_Palette_coloring_words {R M p : ℕ} (hCol : HasColor (X := X) A L S R M p) :
    ∃ c : X → Fin p, Measurable c ∧
      ∀ (x : X) (s : G), s ∈ S → ¬ moveRel (A : Set G) x (s • x) →
        ∀ a ∈ horizontalWordBall A L R M, ∀ b ∈ horizontalWordBall A L R M,
          c x ≠ c (b • (s • (a • x))) := by
  obtain ⟨c,hm,hc⟩ := hCol
  refine ⟨c,hm,?_⟩
  intro x s hs hbad a ha b hb
  have ha' := word_into_ambient A L ((word_horizontal A L R M a).mpr ha)
  have hb' := word_into_ambient A L ((word_horizontal A L R M b).mpr hb)
  have hfa := ambient_mem_subgroup A L ha'
  have hfb := ambient_mem_subgroup A L hb'
  have hg : b*s*a ∈ moves A L S R M :=
    (moves_mem A L S).mpr ⟨a,b,s,ha',hb',hs,rfl⟩
  have hbad' : ¬ moveRel (A : Set G) x ((b*s*a) • x) := by
    rintro ⟨g,hg,hgx⟩
    have haN : s*a⁻¹*s⁻¹ ∈ A :=
      Subgroup.Normal.conj_mem inferInstance _ (A.inv_mem hfa) s
    apply hbad
    refine ⟨(s*a⁻¹*s⁻¹)*b⁻¹*g,A.mul_mem (A.mul_mem haN (A.inv_mem hfb)) hg,?_⟩
    rw [mul_smul _ g, hgx, ←mul_smul]
    simp [mul_assoc]
  simpa only [mul_smul] using hc x (b*s*a) hg hbad'

/-- The horizontal palette can be bounded by a triple exponential in the
original horizontal generator radius. This estimate is independent of the
horizontal word radius. -/
theorem horizontalPaletteExplicit (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ R M : ℕ, ∃ c : X → Fin (tripleExp (C*(R+1))),
      Measurable c ∧
        ∀ (x : X) (s : G), s ∈ S → ¬ moveRel (A : Set G) x (s • x) →
          ∀ a ∈ horizontalWordBall A L R M, ∀ b ∈ horizontalWordBall A L R M,
            c x ≠ c (b • (s • (a • x))) := by
  classical
  obtain ⟨K,_,hK⟩ := generators_card A L
  let step := 1+2*S.sup L.len
  have hstep : 1 ≤ step := by unfold step; omega
  have hSlen (s : G) (hs : s ∈ S) : 2*L.len s ≤ step := by
    have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
    unfold step
    omega
  refine ⟨PaletteScale.slope K step S.card,by unfold PaletteScale.slope; omega,fun R M => ?_⟩
  exact flat_MetabelianProof_Palette_coloring_words A L S (flat_MetabelianProof_Palette_hasColor_bounded A L S hS K step hstep hSlen hK R M)

/-- Lemma 3.1 of the manuscript. A horizontal word-radius change requires no
increase in the palette. -/
theorem horizontalPalette (G X : Type*) [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (L : ProperIntegerLength G) (S : Finset G) (_hS₁ : 1 ∈ S)
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ (K : ℕ) (p : ℕ → ℕ), ∀ R : ℕ, 1 ≤ R →
      1 ≤ p R ∧ logStar (p R) ≤ K * (1 + logStar (R + 1)) ∧
      ∀ M : ℕ, 1 ≤ M →
        ∃ c : X → Fin (p R), Measurable c ∧
          ∀ (x : X) (s : G), s ∈ S → ¬ moveRel (A : Set G) x (s • x) →
            ∀ a ∈ horizontalWordBall A L R M, ∀ b ∈ horizontalWordBall A L R M,
              c x ≠ c (b • (s • (a • x))) := by
  classical
  obtain ⟨K,_,hK⟩ := generators_card A L
  let step := 1+2*S.sup L.len
  have hstep : 1 ≤ step := by unfold step; omega
  have hSlen (s : G) (hs : s ∈ S) : 2*L.len s ≤ step := by
    have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
    unfold step
    omega
  refine ⟨PaletteScale.slope K step S.card+3,palette K step S.card,fun R _ =>
    ⟨palette_pos K step S.card R,palette_logStar K step S.card R,fun M _ => ?_⟩⟩
  exact flat_MetabelianProof_Palette_coloring_words A L S (flat_MetabelianProof_Palette_hasColor_bounded A L S hSinv K step hstep hSlen hK R M)

end MetabelianHyperfinite

end

/- Source: HirschProof.CostWalk -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set
open scoped Pointwise

/-- A path with its exact total integer cost. -/
inductive CostWalk {X : Type*} (step : ℕ → X → X → Prop) : X → X → ℕ → Prop
  | nil (x : X) : CostWalk step x x 0
  | cons {x y z : X} {a b : ℕ} :
      step a x y → CostWalk step y z b → CostWalk step x z (a+b)

namespace CostWalk
variable {X : Type*} {S T : ℕ → X → X → Prop}

theorem append {x y z : X} {a b : ℕ} (h : CostWalk S x y a) (k : CostWalk S y z b) :
    CostWalk S x z (a+b) := by
  induction h with
  | nil => simpa using k
  | cons e _ ih => rw [Nat.add_assoc]; exact .cons e (ih k)

theorem single {x y : X} {a : ℕ} (h : S a x y) : CostWalk S x y a := by
  simpa using (CostWalk.cons h (.nil y))

theorem reverse (hs : ∀ a x y, S a x y → S a y x)
    {x y : X} {a : ℕ} (h : CostWalk S x y a) : CostWalk S y x a := by
  induction h with
  | nil => exact .nil _
  | @cons x y z a b e h ih =>
    rw [Nat.add_comm]
    exact ih.append (single (hs a x y e))

theorem mono (hm : ∀ a x y, S a x y → T a x y)
    {x y : X} {a : ℕ} (h : CostWalk S x y a) : CostWalk T x y a := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (hm _ _ _ e) ih

theorem zero_eq (pos : ∀ {a x y}, S a x y → 0 < a)
    {x y : X} {a : ℕ} (h : CostWalk S x y a) (ha : a = 0) : x = y := by
  cases h with
  | nil => rfl
  | cons e _ => have := pos e; omega

section Measurable
variable [MeasurableSpace X] [MeasurableEq X]
variable (M : ℕ → X → X)

private def flat_HirschProof_CostWalk_eval : List (ℕ × ℕ) → X → X
  | [], x => x
  | (_,i)::w, x => flat_HirschProof_CostWalk_eval w (M i x)

private def flat_HirschProof_CostWalk_valid (S : ℕ → X → X → Prop) : List (ℕ × ℕ) → X → Prop
  | [], _ => True
  | (a,i)::w, x => S a x (M i x) ∧ flat_HirschProof_CostWalk_valid S w (M i x)

private def flat_HirschProof_CostWalk_total : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,_)::w => a + flat_HirschProof_CostWalk_total w

private theorem flat_HirschProof_CostWalk_measurable_eval (hM : ∀ i, Measurable (M i))
    (w : List (ℕ × ℕ)) : Measurable (flat_HirschProof_CostWalk_eval M w) := by
  induction w with
  | nil => exact measurable_id
  | cons ai w ih => exact ih.comp (hM ai.2)

private theorem flat_HirschProof_CostWalk_measurableSet_valid (hM : ∀ i, Measurable (M i))
    (hS : ∀ a, MeasurableSet {p : X×X | S a p.1 p.2})
    (w : List (ℕ × ℕ)) : MeasurableSet {x | flat_HirschProof_CostWalk_valid M S w x} := by
  induction w with
  | nil =>
    change MeasurableSet {x : X | True}
    simp
  | cons ai w ih =>
    exact ((hS ai.1).preimage (measurable_id.prodMk (hM ai.2))).inter
      (ih.preimage (hM ai.2))

private theorem flat_HirschProof_CostWalk_costWalk_of_valid {w : List (ℕ × ℕ)} {x : X} (h : flat_HirschProof_CostWalk_valid M S w x) :
    CostWalk S x (flat_HirschProof_CostWalk_eval M w x) (flat_HirschProof_CostWalk_total w) := by
  induction w generalizing x with
  | nil => exact .nil _
  | cons ai w ih => exact .cons h.1 (ih h.2)

private theorem flat_HirschProof_CostWalk_exists_valid (hmove : ∀ {a x y}, S a x y → ∃ i, M i x = y)
    {a : ℕ} {x y : X} (h : CostWalk S x y a) :
    ∃ w, flat_HirschProof_CostWalk_valid M S w x ∧ flat_HirschProof_CostWalk_eval M w x = y ∧ flat_HirschProof_CostWalk_total w = a := by
  induction h with
  | nil => exact ⟨[],trivial,rfl,rfl⟩
  | @cons x y z a b e h ih =>
    obtain ⟨i,hi⟩ := hmove e
    obtain ⟨w,hw,hw1,hw2⟩ := ih
    refine ⟨(a,i) :: w,?_,?_,?_⟩
    · change S a x (M i x) ∧ flat_HirschProof_CostWalk_valid M S w (M i x)
      rw [hi]; exact ⟨e,hw⟩
    · change flat_HirschProof_CostWalk_eval M w (M i x) = z
      rwa [hi]
    · simpa only [flat_HirschProof_CostWalk_total,hw2]

theorem measurableSet_le (hM : ∀ i, Measurable (M i))
    (hS : ∀ a, MeasurableSet {p : X×X | S a p.1 p.2})
    (hmove : ∀ {a x y}, S a x y → ∃ i, M i x = y) (r : ℕ) :
    MeasurableSet {p : X×X | ∃ a ≤ r, CostWalk S p.1 p.2 a} := by
  have heq : {p : X×X | ∃ a ≤ r, CostWalk S p.1 p.2 a} =
      ⋃ w : List (ℕ × ℕ), {p : X×X | flat_HirschProof_CostWalk_total w ≤ r ∧
        (flat_HirschProof_CostWalk_valid M S w p.1 ∧ flat_HirschProof_CostWalk_eval M w p.1 = p.2)} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨a,ha,hp⟩
      obtain ⟨w,hw,he,ht⟩ := flat_HirschProof_CostWalk_exists_valid M hmove hp
      exact ⟨w,ht.symm ▸ ha,hw,he⟩
    · rintro ⟨w,ha,hw,he⟩
      exact ⟨flat_HirschProof_CostWalk_total w,ha,he ▸ flat_HirschProof_CostWalk_costWalk_of_valid M hw⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro w
  by_cases h : flat_HirschProof_CostWalk_total w ≤ r
  · have hset : {p : X×X | flat_HirschProof_CostWalk_total w ≤ r ∧
        (flat_HirschProof_CostWalk_valid M S w p.1 ∧ flat_HirschProof_CostWalk_eval M w p.1 = p.2)} =
        {p : X×X | flat_HirschProof_CostWalk_valid M S w p.1 ∧ flat_HirschProof_CostWalk_eval M w p.1 = p.2} := by ext p; simp [h]
    rw [hset]
    exact ((flat_HirschProof_CostWalk_measurableSet_valid M hM hS w).preimage measurable_fst).inter
      (measurableSet_eq_fun ((flat_HirschProof_CostWalk_measurable_eval M hM w).comp measurable_fst) measurable_snd)
  · simp [h]

end Measurable

end CostWalk

section Group

variable {G X : Type*} [Group G] [MulAction G X]

/-- All displacements of words of length at most the specified integer. -/
noncomputable def wordBall (A : Finset G) : ℕ → Finset G
  | 0 => {1}
  | k+1 => by classical exact wordBall A k ∪ wordBall A k * A

theorem one_mem_wordBall (A : Finset G) (r : ℕ) : (1 : G) ∈ wordBall A r := by
  classical
  induction r with
  | zero => simp [wordBall]
  | succ n ih => exact Finset.mem_union_left _ ih

theorem wordBall_mono (A : Finset G) : Monotone (wordBall A) := by
  classical
  apply monotone_nat_of_le_succ
  intro n g hg
  exact Finset.mem_union_left _ hg

theorem wordBall_append_mem (A : Finset G) {r : ℕ} {h g : G}
    (hh : h ∈ wordBall A r) (hg : g ∈ A) : h*g ∈ wordBall A (r+1) := by
  classical
  exact Finset.mem_union_right _ (Finset.mul_mem_mul hh hg)

theorem CostWalk.exists_wordBall {S : ℕ → X → X → Prop} (A : Finset G)
    (hstep : ∀ {a x y}, S a x y → 0 < a ∧ ∃ g ∈ A, g • x = y)
    {x y : X} {a : ℕ} (p : CostWalk S x y a) :
    ∃ g ∈ wordBall A a, g • x = y := by
  induction p with
  | nil => exact ⟨1,one_mem_wordBall A 0,one_smul _ _⟩
  | @cons x y z a b h _ ih =>
    obtain ⟨ha,g,hg,hxy⟩ := hstep h
    obtain ⟨h,hh,hyz⟩ := ih
    exact ⟨h*g,wordBall_mono A (by omega) (wordBall_append_mem A hh hg),
      by rw [mul_smul,hxy,hyz]⟩

variable [MeasurableSpace X] [MeasurableEq X] [Countable G]

/-- Positive, Borel generator costs induce a proper extended orbit metric. -/
noncomputable def actionPathNear (A : Finset G) (S : ℕ → X → X → Prop)
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (hstep : ∀ {a x y}, S a x y → 0 < a ∧ ∃ g ∈ A, g • x = y)
    (hsymm : ∀ a x y, S a x y → S a y x)
    (hborel : ∀ a, MeasurableSet {p : X×X | S a p.1 p.2}) : BorelNear X := by
  classical
  let g := Classical.choose (exists_surjective_nat G)
  have hg : Function.Surjective g := Classical.choose_spec (exists_surjective_nat G)
  let M : ℕ → X → X := fun i x => g i • x
  have hM (i : ℕ) : Measurable (M i) := hact (g i)
  have hmove {a : ℕ} {x y : X} (h : S a x y) : ∃ i, M i x = y := by
    obtain ⟨_,v,_,hv⟩ := hstep h
    obtain ⟨i,rfl⟩ := hg v
    exact ⟨i,hv⟩
  exact {
    near := fun r x y => ∃ a ≤ r, CostWalk S x y a
    refl := fun r x => ⟨0,Nat.zero_le r,.nil x⟩
    symm := by
      rintro r x y ⟨a,ha,h⟩
      exact ⟨a,ha,h.reverse hsymm⟩
    mono := by
      rintro r s hrs x y ⟨a,ha,h⟩
      exact ⟨a,ha.trans hrs,h⟩
    triangle := fun ⟨a,ha,h⟩ ⟨b,hb,k⟩ => ⟨a+b,Nat.add_le_add ha hb,h.append k⟩
    zero := fun ⟨a,ha,h⟩ => h.zero_eq (fun e => (hstep e).1) (Nat.eq_zero_of_le_zero ha)
    borel := CostWalk.measurableSet_le M hM hborel hmove
    moves := M
    measurable_moves := hM
    moves_cover := by
      rintro r x y ⟨a,ha,h⟩
      obtain ⟨v,_,hv⟩ := h.exists_wordBall A hstep
      obtain ⟨i,rfl⟩ := hg v
      exact ⟨i,hv⟩
    uniformly_finite := by
      intro r
      refine ⟨(wordBall A r).card,fun x => ⟨(wordBall A r).image (fun g => g • x),
        Finset.card_image_le,?_⟩⟩
      rintro y ⟨a,ha,h⟩
      obtain ⟨v,hv,rfl⟩ := h.exists_wordBall A hstep
      exact Finset.mem_image_of_mem _ (wordBall_mono A ha hv) }

end Group
end LocalHirschHyperfinite

end

/- Source: HirschProof.WeightedStages -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

def SymmetricMoves (A : Finset G) : Prop := ∀ ⦃g : G⦄, g ∈ A → g⁻¹ ∈ A

def unitStep (A : Finset G) (a : ℕ) (x y : X) : Prop :=
  a = 1 ∧ ∃ g ∈ A, g • x = y

theorem measurableSet_unitStep [MeasurableSpace X] [MeasurableEq X] [Countable G]
    (A : Finset G) (hact : ∀ g : G, Measurable (fun x : X => g • x)) (a : ℕ) :
    MeasurableSet {p : X×X | unitStep A a p.1 p.2} := by
  have heq : {p : X×X | unitStep A a p.1 p.2} =
      ⋃ g : ↑A, {p : X×X | a = 1 ∧ g.val • p.1 = p.2} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion,unitStep]
    constructor
    · rintro ⟨ha,g,hg,hgp⟩
      exact ⟨⟨g,hg⟩,ha,hgp⟩
    · rintro ⟨g,ha,hg⟩
      exact ⟨ha,g.val,g.property,hg⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro g
  by_cases ha : a = 1
  · simpa [ha] using measurableSet_eq_fun ((hact g.val).comp measurable_fst)
      (measurable_snd : Measurable (Prod.snd : X×X → X))
  · simp [ha]

variable [MeasurableSpace X] [MeasurableEq X] [Countable G]

/-- Ordinary word orbit metric for a finite symmetric set of generators. -/
noncomputable def wordNear (A : Finset G) (hA : SymmetricMoves A)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) : BorelNear X :=
  actionPathNear A (unitStep A) hact
    (fun ⟨e,h⟩ => ⟨by omega,h⟩)
    (by
      rintro a x y ⟨ha,g,hg,rfl⟩
      exact ⟨ha,g⁻¹,hA hg,inv_smul_smul g x⟩)
    (measurableSet_unitStep A hact)

theorem wordNear_iff_costWalk (A : Finset G) (hA : SymmetricMoves A)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (r : ℕ) (x y : X) :
    (wordNear A hA hact).near r x y ↔ ∃ a ≤ r, CostWalk (unitStep A) x y a := Iff.rfl

theorem wordNear_generator (A : Finset G) (hA : SymmetricMoves A)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) {g : G} (hg : g ∈ A) (x : X) :
    (wordNear A hA hact).near 1 x (g • x) :=
  ⟨1,le_rfl,CostWalk.single ⟨rfl,g,hg,rfl⟩⟩

/-- All edges from stages below n, retaining their original costs.
Any admissible core membership can witness a cost. Taking the least cost
recovers the weighted path metric of the manuscript. -/
def stageStep (S : ℕ → Finset G) (K : ℕ → ℕ → Set X) (n a : ℕ) (x y : X) : Prop :=
  ∃ i < n, ∃ g ∈ S i, ∃ j : ℕ, a = j+1 ∧ g • x = y ∧ x ∈ K i j ∧ y ∈ K i j

theorem stageStep_mono {S : ℕ → Finset G} {K : ℕ → ℕ → Set X} {m n : ℕ} (hmn : m ≤ n) :
    ∀ a x y, stageStep S K m a x y → stageStep S K n a x y := by
  rintro a x y ⟨i,hi,g,hg,j,hj,hxy,hx,hy⟩
  exact ⟨i,hi.trans_le hmn,g,hg,j,hj,hxy,hx,hy⟩

theorem measurableSet_stageStep (S : ℕ → Finset G) (K : ℕ → ℕ → Set X)
    (hK : ∀ i j, MeasurableSet (K i j))
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (n a : ℕ) :
    MeasurableSet {p : X×X | stageStep S K n a p.1 p.2} := by
  have hset : {p : X×X | stageStep S K n a p.1 p.2} =
      ⋃ i : ℕ, ⋃ g : ↑(S i), ⋃ j : ℕ,
        {p : X×X | (i < n ∧ a = j+1) ∧
          (g.val • p.1 = p.2 ∧ p.1 ∈ K i j ∧ p.2 ∈ K i j)} := by
    ext p
    simp only [mem_iUnion,mem_setOf_eq,stageStep]
    constructor
    · rintro ⟨i,hi,g,hg,j,ha,he,hx,hy⟩
      exact ⟨i,⟨g,hg⟩,j,⟨hi,ha⟩,he,hx,hy⟩
    · rintro ⟨i,g,j,⟨hi,ha⟩,he,hx,hy⟩
      exact ⟨i,hi,g.val,g.property,j,ha,he,hx,hy⟩
  rw [hset]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun g =>
    MeasurableSet.iUnion fun j => ?_
  by_cases h : i < n ∧ a = j+1
  · simp only [h,true_and]
    exact (measurableSet_eq_fun ((hact g.val).comp measurable_fst) measurable_snd).inter
      (((hK i j).preimage measurable_fst).inter ((hK i j).preimage measurable_snd))
  · simp [h]

noncomputable def stageNear (S : ℕ → Finset G) (K : ℕ → ℕ → Set X)
    (hS : Monotone S) (hsymm : ∀ n, SymmetricMoves (S n))
    (hK : ∀ n j, MeasurableSet (K n j))
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (n : ℕ) : BorelNear X :=
  actionPathNear (S n) (stageStep S K n) hact
    (by
      rintro a x y ⟨i,hi,g,hg,j,rfl,hxy,_,_⟩
      exact ⟨Nat.succ_pos _,g,hS hi.le hg,hxy⟩)
    (by
      rintro a x y ⟨i,hi,g,hg,j,hj,rfl,hx,hy⟩
      exact ⟨i,hi,g⁻¹,hsymm i hg,j,hj,inv_smul_smul g x,hy,hx⟩)
    (measurableSet_stageStep S K hK hact n)

section Stage
variable (S : ℕ → Finset G) (K : ℕ → ℕ → Set X)
variable (hS : Monotone S) (hsymm : ∀ n, SymmetricMoves (S n))
variable (hK : ∀ n j, MeasurableSet (K n j))
variable (hact : ∀ g : G, Measurable (fun x : X => g • x))

local notation "rho" => stageNear S K hS hsymm hK hact
local notation "phys" => fun n => wordNear (S n) (hsymm n) hact

theorem stageNear_iff_costWalk (n r : ℕ) (x y : X) :
    (rho n).near r x y ↔ ∃ a ≤ r, CostWalk (stageStep S K n) x y a := Iff.rfl

theorem stageNear_compatible {m n : ℕ} (hmn : m ≤ n) {r : ℕ} {x y : X}
    (h : (rho m).near r x y) : (rho n).near r x y := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨a,ha,p.mono (stageStep_mono hmn)⟩

include hS in
theorem stageStep_phys {i n a : ℕ} (hin : i ≤ n) {x y : X}
    (h : stageStep S K (i+1) a x y) : (phys n).near a x y := by
  obtain ⟨k,hk,g,hg,j,rfl,rfl,_,_⟩ := h
  exact (phys n).mono (Nat.succ_le_succ (Nat.zero_le j))
    (wordNear_generator (S n) (hsymm n) hact (hS (by omega) hg) x)

include hS in
theorem costWalk_phys {i n a : ℕ} (hin : i ≤ n) {x y : X}
    (h : CostWalk (stageStep S K (i+1)) x y a) : (phys n).near a x y := by
  induction h with
  | nil => exact (phys n).refl _ _
  | cons e _ ih =>
    exact (phys n).triangle (stageStep_phys S K hS hsymm hact hin e) ih

theorem stageNear_phys {n r : ℕ} {x y : X} (h : (rho (n+1)).near r x y) :
    (phys n).near r x y := by
  obtain ⟨a,ha,p⟩ := h
  exact (phys n).mono ha (costWalk_phys S K hS hsymm hact le_rfl p)

include hS in
/-- A short path outside the new core neighborhood cannot use a new edge. -/
theorem costWalk_old_of_outside {n a r : ℕ} {x y : X}
    (hKm : Monotone (K n)) (p : CostWalk (stageStep S K (n+1)) x y a)
    (ha : a ≤ r) (hx : x ∉ (phys n).thicken (K n r) r) :
    CostWalk (stageStep S K n) x y a := by
  induction p generalizing r with
  | nil => exact .nil _
  | @cons x y z a b he p ih =>
    have heold : stageStep S K n a x y := by
      obtain ⟨i,hi,g,hg,j,hj,hxy,hxj,hyj⟩ := he
      have hne : i ≠ n := by
        intro h
        subst i
        exact hx ⟨x,hKm (by omega) hxj,(phys n).refl _ _⟩
      exact ⟨i,by omega,g,hg,j,hj,hxy,hxj,hyj⟩
    have hy : y ∉ (phys n).thicken (K n (r-a)) (r-a) := by
      rintro ⟨u,hu,hyu⟩
      have hxu := (phys n).triangle (stageStep_phys S K hS hsymm hact le_rfl he) hyu
      exact hx ⟨u,hKm (Nat.sub_le _ _) hu,(phys n).mono (by omega) hxu⟩
    exact .cons heold (ih (by omega) hy)

theorem stageNear_old_of_outside {n r : ℕ} {x y : X}
    (hKm : Monotone (K n)) (h : (rho (n+1)).near r x y)
    (hx : x ∉ (phys n).thicken (K n r) r) : (rho n).near r x y := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨a,ha,costWalk_old_of_outside S K hS hsymm hact hKm p ha hx⟩

theorem stageNear_zero (r : ℕ) {x y : X} (h : (rho 0).near r x y) : x = y := by
  obtain ⟨a,_,p⟩ := h
  cases p with
  | nil => rfl
  | cons he _ =>
    obtain ⟨i,hi,_⟩ := he
    exact (Nat.not_lt_zero i hi).elim

end Stage

end LocalHirschHyperfinite

end

/- Source: HirschProof.ChartModel -/
section

set_option autoImplicit false

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite
namespace ChartModel

variable {Γ : Type*} [Group Γ] [Countable Γ]

abbrev Layer (Γ : Type*) [Group Γ] := {S : Finset Γ // (1 : Γ) ∉ S}
abbrev Addr (Γ : Type*) [Group Γ] := Layer Γ × Γ
abbrev Palette (cap : Layer Γ → ℕ) (j : Layer Γ) :=
  Fin (max (cap j) (2 * j.val.card) + 1)
abbrev Patterns (cap : Layer Γ → ℕ) := (a : Addr Γ) → Palette cap a.1

def Proper (cap : Layer Γ → ℕ) (p : Patterns cap) : Prop :=
  ∀ (j : Layer Γ) (u : Γ), u ∈ j.val → ∀ v : Γ, p (j,u*v) ≠ p (j,v)

abbrev Space (cap : Layer Γ → ℕ) := {p : Patterns cap // Proper cap p}

variable (cap : Layer Γ → ℕ)

theorem isClosed_proper : IsClosed {p : Patterns cap | Proper cap p} := by
  have he : {p : Patterns cap | Proper cap p} =
      ⋂ j : Layer Γ, ⋂ u : ↥j.val, ⋂ v : Γ,
        {p : Patterns cap | p (j,u.val*v) ≠ p (j,v)} := by
    ext p
    simp [Proper, Subtype.forall]
  rw [he]
  refine isClosed_iInter fun j => isClosed_iInter fun u => isClosed_iInter fun v => ?_
  let f : Patterns cap → Palette cap j × Palette cap j :=
    fun p => (p (j,u.val*v), p (j,v))
  have hf : Continuous f := (continuous_apply (j,u.val*v)).prodMk (continuous_apply (j,v))
  exact (isClosed_discrete {p : Palette cap j × Palette cap j | p.1 ≠ p.2}).preimage hf

instance : CompactSpace (Space cap) :=
  isCompact_iff_compactSpace.mp (isClosed_proper cap).isCompact

instance : SecondCountableTopology (Space cap) := by
  letI : Countable (Addr Γ) := inferInstanceAs (Countable ({s : Finset Γ // (1 : Γ) ∉ s} × Γ))
  letI : SecondCountableTopology (Patterns cap) :=
    inferInstanceAs (SecondCountableTopology ((a : Addr Γ) → Palette cap a.1))
  exact Subtype.secondCountableTopology ({p : Patterns cap | Proper cap p} : Set (Patterns cap))

instance : MetrizableSpace (Space cap) := metrizableSpace_of_t3_secondCountable _

instance : MeasurableSpace (Space cap) := borel _
instance : BorelSpace (Space cap) := ⟨rfl⟩

instance : MulAction Γ (Space cap) where
  smul g z := ⟨fun a => z.val (a.1,a.2*g), by
    intro j u hu v
    change z.val (j,(u*v)*g) ≠ z.val (j,v*g)
    rw [mul_assoc]
    exact z.property j u hu (v*g)⟩
  one_smul z := by
    apply Subtype.ext
    funext a
    change z.val (a.1,a.2 * 1) = z.val a
    rw [mul_one]
  mul_smul g h z := by
    apply Subtype.ext
    funext a
    change z.val (a.1,a.2 * (g*h)) = z.val (a.1,(a.2*g)*h)
    rw [mul_assoc]

@[simp] theorem smul_val (g : Γ) (z : Space cap) (a : Addr Γ) :
    (g • z).val a = z.val (a.1, a.2*g) := rfl

theorem continuous_translate (g : Γ) : Continuous (fun z : Space cap => g • z) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun a => (continuous_apply (a.1,a.2*g)).comp continuous_subtype_val

theorem free (g : Γ) (z : Space cap) (h : g • z = z) : g = 1 := by
  classical
  by_contra! hg
  let j : Layer Γ := ⟨{g}, by simpa using hg.symm⟩
  have hp := z.property j g (Finset.mem_singleton_self _) 1
  apply hp
  have he := congrArg (fun p : Space cap => p.val (j,1)) h
  change z.val (j,1*g) = z.val (j,1) at he
  rwa [mul_one, ← one_mul g]

/-- A finite word pattern at each layer is fixed by requiring equality at its observed sites. -/
def cylinder (a : Finset (Addr Γ)) (z : Space cap) : Set (Space cap) :=
  {y | ∀ i ∈ a, y.val i = z.val i}

theorem isClopen_cylinder (a : Finset (Addr Γ)) (z : Space cap) : IsClopen (cylinder cap a z) := by
  have he : cylinder cap a z =
      ⋂ i : ↥a, (fun y : Space cap => y.val i.val) ⁻¹' {z.val i.val} := by
    ext y
    simp [cylinder, Subtype.forall]
  rw [he]
  apply isClopen_iInter_of_finite
  intro i
  exact ⟨(isClosed_discrete _).preimage ((continuous_apply i.val).comp continuous_subtype_val),
    (isOpen_discrete _).preimage ((continuous_apply i.val).comp continuous_subtype_val)⟩

theorem cylinder_in_open {O : Set (Space cap)} (hO : IsOpen O) {z : Space cap}
    (hz : z ∈ O) : ∃ a : Finset (Addr Γ), cylinder cap a z ⊆ O := by
  classical
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hO
  let B (a : Addr Γ) : Set (Set (Palette cap a.1)) := {s | ∃ x, s = {x}}
  have hB (a : Addr Γ) : IsTopologicalBasis (B a) := isTopologicalBasis_singletons _
  obtain ⟨U',⟨V,T,hV,rfl⟩,hz',hsub⟩ :=
    (isTopologicalBasis_pi hB).exists_subset_of_mem_open hz hU
  refine ⟨T, fun y hy => hsub ?_⟩
  intro i hi
  simpa only [show y.val i = z.val i from hy i hi] using hz' i hi

theorem clopen_basis :
    IsTopologicalBasis {U : Set (Space cap) | IsClopen U} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · exact fun U hU => hU.2
  · intro z U hz hU
    obtain ⟨a,ha⟩ := cylinder_in_open cap hU hz
    exact ⟨cylinder cap a z, isClopen_cylinder cap a z, fun _ _ => rfl, ha⟩

/-- On the compact chart every continuous discrete-valued rule has a finite window. -/
theorem finite_window {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    (f : Space cap → V) (hf : Continuous f) :
    ∃ a : Finset (Addr Γ), ∀ x y : Space cap,
      (∀ i ∈ a, x.val i = y.val i) → f x = f y := by
  classical
  have hcell (z : Space cap) : ∃ a : Finset (Addr Γ),
      cylinder cap a z ⊆ f ⁻¹' {f z} :=
    cylinder_in_open cap ((isOpen_discrete _).preimage hf) rfl
  choose supp hsupp using hcell
  have hcover : (univ : Set (Space cap)) ⊆ ⋃ z : Space cap, cylinder cap (supp z) z := by
    intro z _
    exact mem_iUnion.mpr ⟨z,fun _ _ => rfl⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Space cap => cylinder cap (supp z) z)
    (fun z => (isClopen_cylinder cap (supp z) z).2) hcover
  refine ⟨T.biUnion supp, fun x y hxy => ?_⟩
  have h := hT (mem_univ x)
  simp only [mem_iUnion] at h
  obtain ⟨z,hz,hxz⟩ := h
  have hyz : y ∈ cylinder cap (supp z) z := fun i hi =>
    (hxy i (Finset.mem_biUnion.mpr ⟨z,hz,hi⟩)).symm.trans (hxz i hi)
  exact (hsupp z hxz).trans (hsupp z hyz).symm

end ChartModel
end LocalHirschHyperfinite

end

/- Source: HirschProof.ChartExtensions -/
section

set_option autoImplicit false

open Set

namespace LocalHirschHyperfinite.ChartModel

variable {Γ : Type*} [Group Γ] [Countable Γ]
variable (cap : Layer Γ → ℕ) (j : Layer Γ)

def ProperOn (D : Finset Γ) (c : Γ → Palette cap j) : Prop :=
  ∀ a ∈ j.val, ∀ v ∈ D, a*v ∈ D → c (a*v) ≠ c v

private noncomputable def flat_HirschProof_ChartExtensions_neighbors (v : Γ) : Finset Γ := by
  classical
  exact (j.val.image (fun t => t*v)) ∪ (j.val.image (fun t => t⁻¹*v))

private theorem flat_HirschProof_ChartExtensions_neighbors_card (v : Γ) : (flat_HirschProof_ChartExtensions_neighbors j v).card ≤ 2 * j.val.card := by
  classical
  unfold flat_HirschProof_ChartExtensions_neighbors
  have h := Finset.card_union_le (j.val.image (fun t => t*v))
    (j.val.image (fun t => t⁻¹*v))
  exact h.trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by omega))

private theorem flat_HirschProof_ChartExtensions_exists_fresh (c : Γ → Palette cap j) (v : Γ) :
    ∃ i : Palette cap j, ∀ t ∈ flat_HirschProof_ChartExtensions_neighbors j v, i ≠ c t := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset (Palette cap j)) ⊆ (flat_HirschProof_ChartExtensions_neighbors j v).image c := by
    intro i _
    obtain ⟨t,ht,rfl⟩ := h i
    exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  have hc := ((Finset.card_le_card hs).trans Finset.card_image_le).trans (flat_HirschProof_ChartExtensions_neighbors_card j v)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem flat_HirschProof_ChartExtensions_extend_one (D : Finset Γ) (c : Γ → Palette cap j) (hc : ProperOn cap j D c)
    (x : Γ) :
    ∃ d : Γ → Palette cap j, ProperOn cap j (by classical exact insert x D) d ∧
      ∀ v ∈ D, d v = c v := by
  classical
  by_cases hx : x ∈ D
  · exact ⟨c, by simpa [hx] using hc, fun _ _ => rfl⟩
  obtain ⟨q,hq⟩ := flat_HirschProof_ChartExtensions_exists_fresh cap j c x
  let d := Function.update c x q
  have hother (v : Γ) (hv : v ≠ x) : d v = c v := Function.update_of_ne hv q c
  have hat : d x = q := Function.update_self _ _ _
  refine ⟨d, ?_, fun v hv => hother v (fun h => hx (h ▸ hv))⟩
  intro a ha v hv hav
  have ha1 : a ≠ 1 := fun h => j.prop (h ▸ ha)
  by_cases hvx : v = x
  · subst v
    have hne : a*x ≠ x := by simpa using ha1
    rw [hat, hother (a*x) hne, ne_comm]
    exact hq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  · by_cases hax : a*v = x
    · rw [hax, hat, hother _ hvx]
      have hv' : a⁻¹*x = v := by rw [← hax, inv_mul_cancel_left]
      exact hq _ (hv' ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
    · rw [hother _ hax, hother _ hvx]
      exact hc a ha v ((Finset.mem_insert.mp hv).resolve_left hvx)
        ((Finset.mem_insert.mp hav).resolve_left hax)

/-- A finite proper pattern extends to the entire Cayley graph of the layer. -/
theorem extend_layer (D : Finset Γ) (c : Γ → Palette cap j) (hc : ProperOn cap j D c) :
    ∃ q : Γ → Palette cap j, (∀ u ∈ j.val, ∀ v, q (u*v) ≠ q v) ∧ ∀ v ∈ D, q v = c v := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat Γ
  let Stage := {s : Finset Γ × (Γ → Palette cap j) // ProperOn cap j s.1 s.2}
  let s₀ : Stage := ⟨(D,c),hc⟩
  let step (n : ℕ) (s : Stage) := flat_HirschProof_ChartExtensions_extend_one cap j s.val.1 s.val.2 s.prop (e n)
  let next (n : ℕ) (s : Stage) : Stage :=
    ⟨(insert (e n) s.val.1,(step n s).choose),(step n s).choose_spec.1⟩
  let S : ℕ → Stage := Nat.rec s₀ next
  have hDomain (n : ℕ) : (S (n+1)).val.1 = insert (e n) (S n).val.1 := rfl
  have hStable (n : ℕ) (v : Γ) (hv : v ∈ (S n).val.1) :
      (S (n+1)).val.2 v = (S n).val.2 v := (step n (S n)).choose_spec.2 v hv
  have hDom : Monotone (fun n => (S n).val.1) :=
    monotone_nat_of_le_succ fun n => by
      change (S n).val.1 ⊆ (S (n+1)).val.1
      rw [hDomain]
      exact Finset.subset_insert _ _
  have hEq (n m : ℕ) (hnm : n ≤ m) (v : Γ) (hv : v ∈ (S n).val.1) :
      (S m).val.2 v = (S n).val.2 v := by
    refine Nat.le_induction rfl (fun r hnr ih => ?_) m hnm
    exact (hStable r v (hDom hnr hv)).trans ih
  have occurs (v : Γ) : ∃ n, v ∈ (S n).val.1 := by
    obtain ⟨n,rfl⟩ := he v
    exact ⟨n+1,by rw [hDomain]; exact Finset.mem_insert_self _ _⟩
  let q (v : Γ) := (S (occurs v).choose).val.2 v
  have hq (n : ℕ) (v : Γ) (hv : v ∈ (S n).val.1) : q v = (S n).val.2 v := by
    let m := max n (occurs v).choose
    exact (hEq _ m (le_max_right _ _) v (occurs v).choose_spec).symm.trans
      (hEq n m (le_max_left _ _) v hv)
  refine ⟨q,?_,fun v hv => hq 0 v hv⟩
  intro u hu v
  let m := max (occurs v).choose (occurs (u*v)).choose
  have hv : v ∈ (S m).val.1 := hDom (le_max_left _ _) (occurs v).choose_spec
  have huv : u*v ∈ (S m).val.1 := hDom (le_max_right _ _) (occurs (u*v)).choose_spec
  rw [hq m v hv, hq m (u*v) huv]
  exact (S m).prop u hu v hv huv

/-- The complete compact chart realizes any finite family of valid partial layer patterns. -/
theorem extend_patterns (D : Layer Γ → Finset Γ) (c : Patterns cap)
    (hc : ∀ j, ProperOn cap j (D j) (fun v => c (j,v))) :
    ∃ z : Space cap, ∀ j v, v ∈ D j → z.val (j,v) = c (j,v) := by
  classical
  have hext (i : Layer Γ) := extend_layer cap i (D i) (fun v => c (i,v)) (hc i)
  choose q hq hEq using hext
  let z : Space cap := ⟨fun a => q a.1 a.2, fun j u hu v => hq j u hu v⟩
  exact ⟨z,hEq⟩

end LocalHirschHyperfinite.ChartModel

end

/- Source: Definitions.Def_LocalHirsch20261125 -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite

/-- The rationalization of the `n`th abelian factor of the derived series.
Abelianizing the `n`th derived subgroup quotients it by its own commutator subgroup. -/
abbrev RationalDerivedFactor (G : Type*) [Group G] (n : ℕ) :=
  TensorProduct ℤ ℚ (Additive (Abelianization (derivedSeries G n)))

/-- Finite Hirsch length for a solvable group. Solvability makes the
derived series terminate, so the sum of the finitely many ranks is finite. -/
def IsSolvableFiniteHirsch (G : Type*) [Group G] : Prop :=
  Group.IsSolvable G ∧ ∀ n : ℕ, Module.Finite ℚ (RationalDerivedFactor G n)

def IsVirtuallySolvableFiniteHirsch (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsSolvableFiniteHirsch H

def IsLocallyVirtuallySolvableFiniteHirsch (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → IsVirtuallySolvableFiniteHirsch H

def BorelAction (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∀ g : G, Measurable (fun x : X => g • x)

def orbitRel (G : Type*) {X : Type*} [Group G] [MulAction G X] (x y : X) : Prop :=
  ∃ g : G, g • x = y

def BorelEquivalence {X : Type*} [MeasurableSpace X] (E : X → X → Prop) : Prop :=
  Equivalence E ∧ MeasurableSet {p : X × X | E p.1 p.2}

def IsHyperfinite {X : Type*} [MeasurableSpace X] (E : X → X → Prop) : Prop :=
  BorelEquivalence E ∧
    ∃ F : ℕ → X → X → Prop,
      Monotone F ∧
      (∀ n, BorelEquivalence (F n) ∧ ∀ x, {y | F n x y}.Finite) ∧
      ∀ x y, E x y ↔ ∃ n, F n x y

end LocalHirschHyperfinite

end

/- Source: HirschProof.ChartComponents -/
section

set_option autoImplicit false

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite
universe u

section Moves
variable {G X : Type*} [Group G] [MulAction G X]

def TestEdge (K : Finset G) (U : Set X) (x y : X) : Prop :=
  x ∈ U ∧ y ∈ U ∧ ∃ g ∈ K, g • x = y

def TestComponent (K : Finset G) (U : Set X) (x y : X) : Prop :=
  x ∈ U ∧ Relation.ReflTransGen (TestEdge K U) x y

variable [Countable G] [MeasurableSpace X] [MeasurableEq X]

theorem wordNear_one_iff_move (K : Finset G) (hK : SymmetricMoves K) (h1 : (1 : G) ∈ K)
    (hact : BorelAction G X) {x y : X} :
    (wordNear K hK hact).near 1 x y ↔ ∃ g ∈ K, g • x = y := by
  constructor
  · rintro ⟨a,ha,h⟩
    cases h with
    | nil => exact ⟨1,h1,one_smul _ _⟩
    | @cons u v w a b hstep htail =>
      have hap : a = 1 := hstep.1
      have hz : b = 0 := by omega
      have hvw := htail.zero_eq (fun e => by have := e.1; omega) hz
      obtain ⟨g,hg,heq⟩ := hstep.2
      exact ⟨g,hg,heq.trans hvw⟩
  · rintro ⟨g,hg,he⟩
    rw [← he]
    exact wordNear_generator K hK hact hg x

theorem wordNear_comp_iff_testComponent (K : Finset G) (hK : SymmetricMoves K) (h1 : (1 : G) ∈ K)
    (hact : BorelAction G X) (U : Set X) (x y : X) :
    (wordNear K hK hact).comp 1 U x y ↔ TestComponent K U x y := by
  have he : (wordNear K hK hact).edge 1 U = TestEdge K U := by
    funext x y
    apply propext
    exact and_congr_right fun _ => and_congr_right fun _ => wordNear_one_iff_move K hK h1 hact
  change x ∈ U ∧ Relation.ReflTransGen ((wordNear K hK hact).edge 1 U) x y ↔ _
  rw [he]
  rfl

end Moves

/-- The clopen finite-component form of the dynamic dimension bound for compact free actions. -/
def CompactClopenDADLE (G : Type u) [Group G] (d : ℕ) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] [MulAction G Z],
    IsTopologicalBasis {U : Set Z | IsClopen U} →
    (∀ g : G, Continuous (fun z : Z => g • z)) →
    (∀ g : G, ∀ z : Z, g • z = z → g = 1) →
    ∀ (K : Finset G), SymmetricMoves K →
    ∃ U : Fin (d+1) → Set Z,
      (∀ i, IsClopen (U i)) ∧ (∀ z, ∃ i, z ∈ U i) ∧
      ∃ N : ℕ, ∀ i z, ∃ F : Finset Z, F.card ≤ N ∧
        ∀ w, TestComponent K (U i) z w → w ∈ F

namespace ChartModel
variable {Γ : Type*} [Group Γ] [Countable Γ] (cap : Layer Γ → ℕ)

theorem smul_injective (z : Space cap) :
    Function.Injective (fun g : Γ => g • z) := by
  intro g h he
  change g • z = h • z at he
  have hh : (h⁻¹*g) • z = z := by rw [mul_smul,he,inv_smul_smul]
  have hp := free cap _ _ hh
  have hp' := congrArg (fun q : Γ => h*q) hp
  simpa using hp'

theorem components_in_wordBall (K : Finset Γ) (hK : SymmetricMoves K) (h1 : (1 : Γ) ∈ K)
    {U : Set (Space cap)} {N : ℕ}
    (hsmall : ∀ z, ∃ F : Finset (Space cap), F.card ≤ N ∧
      ∀ w, TestComponent K U z w → w ∈ F)
    {z w : Space cap} (h : TestComponent K U z w) :
    ∃ g ∈ wordBall K N, g • z = w := by
  have hact : BorelAction Γ (Space cap) := fun g => (continuous_translate cap g).measurable
  let D : BorelNear (Space cap) := wordNear K hK hact
  have small (z : Space cap) : ∃ F : Finset (Space cap), F.card ≤ N ∧
      ∀ w, D.comp 1 U z w → w ∈ F := by
    obtain ⟨F,hF,hh⟩ := hsmall z
    exact ⟨F,hF,fun w h => hh w ((wordNear_comp_iff_testComponent K hK h1 hact U z w).mp h)⟩
  have hn : D.near (1*N) z w := D.boundComp_of_small small
    ((wordNear_comp_iff_testComponent K hK h1 hact U z w).mpr h)
  obtain ⟨a,ha,hw⟩ := hn
  obtain ⟨g,hg,he⟩ := hw.exists_wordBall K (fun h => ⟨by have := h.1; omega,h.2⟩)
  exact ⟨g,wordBall_mono K (by simpa using ha) hg,he⟩

theorem test_trans {K : Finset Γ} {U : Set (Space cap)} {z w y : Space cap}
    (h : TestComponent K U z w) (h' : TestComponent K U w y) : TestComponent K U z y :=
  ⟨h.1,h.2.trans h'.2⟩

theorem test_symm {K : Finset Γ} (hK : SymmetricMoves K) {U : Set (Space cap)}
    {z w : Space cap} (h : TestComponent K U z w) : TestComponent K U w z := by
  have he : Symmetric (TestEdge K U) := fun x y e => by
    obtain ⟨g,hg,he⟩ := e.2.2
    exact ⟨e.2.1,e.1,g⁻¹,hK hg,by rw [← he,inv_smul_smul]⟩
  have hh : w ∈ U := by
    obtain ⟨hz,p⟩ := h
    cases p with
    | refl => exact hz
    | tail _ e => exact e.2.1
  have rev {a b : Space cap} (p : Relation.ReflTransGen (TestEdge K U) a b) :
      Relation.ReflTransGen (TestEdge K U) b a := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact (Relation.ReflTransGen.single (he e)).trans ih
  exact ⟨hh,rev h.2⟩

/-- A finite displacement table determines components from finitely many membership tests. -/
theorem components_agree (K V : Finset Γ) (h1 : (1 : Γ) ∈ V)
    (U : Set (Space cap))
    (hV : ∀ x y, TestComponent K U x y → ∃ g ∈ V, g • x = y)
    {z z' : Space cap} (hs : ∀ g ∈ V, g • z ∈ U ↔ g • z' ∈ U)
    (g : Γ) :
    TestComponent K U z (g • z) ↔ TestComponent K U z' (g • z') := by
  suffices move : ∀ (z z' : Space cap),
      (∀ g ∈ V, g • z ∈ U ↔ g • z' ∈ U) →
      TestComponent K U z (g • z) → TestComponent K U z' (g • z') by
    exact ⟨move z z' hs,move z' z (fun g hg => (hs g hg).symm)⟩
  intro z z' hh h
  have hz' : z' ∈ U := by
    have he := hh 1 h1
    simpa only [one_smul] using he.mp (by simpa only [one_smul] using h.1)
  obtain ⟨hz,p⟩ := h
  have transfer {w : Space cap} (p : Relation.ReflTransGen (TestEdge K U) z w) :
      ∀ a : Γ, a • z = w → Relation.ReflTransGen (TestEdge K U) z' (a • z') := by
    induction p with
    | refl =>
      intro a ha
      rw [free cap a z ha,one_smul]
    | @tail x y p e ih =>
      intro b hb
      obtain ⟨a,ha,haz⟩ := hV z x ⟨hz,p⟩
      obtain ⟨t,ht,hte⟩ := e.2.2
      have hbV : b ∈ V := by
        obtain ⟨v,hv,hve⟩ := hV z y ⟨hz,p.tail e⟩
        exact (smul_injective cap z (hve.trans hb.symm)) ▸ hv
      have hba : t*a = b := smul_injective cap z (by
        change (t*a) • z = b • z
        rw [mul_smul,haz,hte,hb])
      apply (ih a haz).tail
      refine ⟨(hh a ha).mp (haz ▸ e.1),(hh b hbV).mp (hb ▸ e.2.1),t,ht,?_⟩
      rw [← mul_smul,hba]
  exact ⟨hz',transfer p g rfl⟩

end ChartModel
end LocalHirschHyperfinite

end

/- Source: HirschProof.ChartRules -/
section

set_option autoImplicit false

open Set Topology

namespace LocalHirschHyperfinite.ChartModel

variable {Γ : Type*} [Group Γ] [Countable Γ] (cap : Layer Γ → ℕ)

/-- The finite observations, output color, and normalizing displacement of a chart. -/
structure Rules (K : Finset Γ) (d : ℕ) where
  V : Finset Γ
  W : Finset (Addr Γ)
  color : Space cap → Fin (d+1)
  normalizer : Space cap → Γ
  normalizer_mem : ∀ z, normalizer z ∈ V
  read : ∀ x y, (∀ a ∈ W, x.val a = y.val a) →
    color x = color y ∧ normalizer x = normalizer y
  equivariant : ∀ z g, g ∈ K → color z = color (g • z) →
    normalizer (g • z) * g = normalizer z

set_option maxHeartbeats 1000000 in
theorem exists_rules (K : Finset Γ) (hK : SymmetricMoves K) (h1 : (1 : Γ) ∈ K) (d : ℕ)
    (hDAD : CompactClopenDADLE Γ d) : Nonempty (Rules cap K d) := by
  classical
  obtain ⟨U,hU,hCover,N,hN⟩ := hDAD (Space cap) (clopen_basis cap) (continuous_translate cap)
    (free cap) K hK
  let V := wordBall K N
  have hV₁ : (1 : Γ) ∈ V := one_mem_wordBall K N
  have hV (i : Fin (d+1)) (z w : Space cap) (h : TestComponent K (U i) z w) :
      ∃ t ∈ V, t • z = w := components_in_wordBall cap K hK h1 (hN i) h
  let J : Layer Γ := ⟨((V ×ˢ V).image fun p : Γ × Γ => p.2 * p.1⁻¹).erase 1, by simp⟩
  let label (z : Space cap) : Palette cap J := z.val (J,1)
  have hLabel (z : Space cap) {a b : Γ} (ha : a ∈ V) (hb : b ∈ V) (he : a ≠ b) :
      label (a • z) ≠ label (b • z) := by
    have hba : b*a⁻¹ ≠ 1 := by
      intro h
      have hg := congrArg (fun t : Γ => t*a) h
      apply he
      simpa [mul_assoc] using hg.symm
    have hmem : b*a⁻¹ ∈ J.val := Finset.mem_erase.mpr
      ⟨hba, Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
    have h := z.property J (b*a⁻¹) hmem a
    have hb' : b*a⁻¹*a = b := by simp [mul_assoc]
    rw [hb'] at h
    change z.val (J,1*a) ≠ z.val (J,1*b)
    rw [one_mul,one_mul]
    exact h.symm
  have hc (z : Space cap) : ∃ i : Fin (d+1), z ∈ U i ∧ ∀ j, z ∈ U j → i ≤ j := by
    let A := Finset.univ.filter (fun i : Fin (d+1) => z ∈ U i)
    have hA : A.Nonempty := by
      obtain ⟨i,hi⟩ := hCover z
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact ⟨A.min' hA,(Finset.mem_filter.mp (A.min'_mem hA)).2,
      fun j hj => A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
  choose c hcMem hcMin using hc
  have hm (z : Space cap) :
      ∃ t ∈ V, TestComponent K (U (c z)) z (t • z) ∧
        ∀ w, TestComponent K (U (c z)) z w → label (t • z) ≤ label w := by
    let A := V.filter (fun t => TestComponent K (U (c z)) z (t • z))
    have hA : A.Nonempty := by
      refine ⟨1,Finset.mem_filter.mpr ⟨hV₁,?_⟩⟩
      rw [one_smul]
      exact ⟨hcMem z,.refl⟩
    obtain ⟨t,ht,htMin⟩ := A.exists_min_image (fun t => label (t • z)) hA
    refine ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2,fun w hw => ?_⟩
    obtain ⟨s,hs,rfl⟩ := hV _ _ _ hw
    exact htMin s (Finset.mem_filter.mpr ⟨hs,hw⟩)
  choose m hmV hmComp hmMin using hm
  have obs (j : Fin (d+1) × ↥V) : ∃ win : Finset (Addr Γ),
      ∀ x y : Space cap, (∀ a ∈ win, x.val a = y.val a) →
        (j.2.val • x ∈ U j.1 ↔ j.2.val • y ∈ U j.1) := by
    let A := (fun z : Space cap => j.2.val • z) ⁻¹' U j.1
    have hA : IsClopen A := (hU j.1).preimage (continuous_translate cap j.2.val)
    let bit (z : Space cap) := if z ∈ A then true else false
    have hb : Continuous bit := by
      show Continuous (A.piecewise (fun _ => true) (fun _ => false))
      exact continuous_piecewise (by rw [hA.frontier_eq]; simp) continuousOn_const continuousOn_const
    obtain ⟨W,hW⟩ := finite_window cap bit hb
    refine ⟨W,fun x y h => ?_⟩
    have he := hW x y h
    change x ∈ A ↔ y ∈ A
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all [bit]
  choose win hwin using obs
  let W : Finset (Addr Γ) := Finset.univ.biUnion win ∪ V.image (J,·)
  have ho {x y : Space cap} (hxy : ∀ a ∈ W, x.val a = y.val a) :
      ∀ i t, t ∈ V → (t • x ∈ U i ↔ t • y ∈ U i) := by
    intro i t ht
    let j : Fin (d+1) × ↥V := (i,⟨t,ht⟩)
    exact hwin j x y fun a ha => hxy a (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩))
  have hLabels {x y : Space cap} (hxy : ∀ a ∈ W, x.val a = y.val a) :
      ∀ t ∈ V, label (t • x) = label (t • y) := by
    intro t ht
    change x.val (J,1*t) = y.val (J,1*t)
    rw [one_mul]
    exact hxy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (J,·) ht))
  refine ⟨⟨V,W,c,m,hmV,?_,?_⟩⟩
  · intro x y hxy
    have hcc : c x = c y := by
      apply le_antisymm
      · apply hcMin x
        have hh := ho hxy (c y) 1 hV₁
        simpa only [one_smul] using hh.mpr (by simpa only [one_smul] using hcMem y)
      · apply hcMin y
        have hh := ho hxy (c x) 1 hV₁
        simpa only [one_smul] using hh.mp (by simpa only [one_smul] using hcMem x)
    refine ⟨hcc,?_⟩
    have hTest (g : Γ) :
        TestComponent K (U (c x)) x (g • x) ↔ TestComponent K (U (c y)) y (g • y) := by
      rw [← hcc]
      exact components_agree cap K V hV₁ (U (c x)) (hV (c x)) (ho hxy (c x)) g
    have hle₁ := hmMin x _ ((hTest (m y)).mpr (hmComp y))
    have hle₂ := hmMin y _ ((hTest (m x)).mp (hmComp x))
    have hmx := hLabels hxy (m x) (hmV x)
    have hmy := hLabels hxy (m y) (hmV y)
    rw [← hmx,← hmy] at hle₂
    by_contra hn
    exact hLabel x (hmV x) (hmV y) hn (le_antisymm hle₁ hle₂)
  · intro z g hg heq
    have hzg : TestComponent K (U (c z)) z (g • z) :=
      ⟨hcMem z,.single ⟨hcMem z,heq.symm ▸ hcMem (g • z),g,hg,rfl⟩⟩
    have hgNorm := hmComp (g • z)
    rw [← heq] at hgNorm
    have h₁ := test_trans cap hzg hgNorm
    have h₂ := test_trans cap (test_symm cap hK hzg) (hmComp z)
    have hle₁ := hmMin z _ h₁
    have hle₂ := hmMin (g • z) _ (heq ▸ h₂)
    obtain ⟨t,ht,hEq⟩ := hV _ _ _ h₁
    have hmark : label (m z • z) = label (t • z) := by
      rw [hEq]
      exact le_antisymm hle₁ hle₂
    have hmEq : m z = t := by
      by_contra hn
      exact hLabel z (hmV z) ht hn hmark
    apply smul_injective cap z
    change (m (g • z) * g) • z = m z • z
    rw [mul_smul, hmEq, hEq]

end LocalHirschHyperfinite.ChartModel

end

/- Source: MetabelianProof.PaletteExtension -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d p : ℕ}

/-- A coloring is proper on a domain when it separates every edge inside that domain. -/
def ProperOn (edge : Fin d → X → X) (D : Set X) (q : X → Fin p) : Prop :=
  ∀ i x, x ∈ D → edge i x ∈ D → edge i x ≠ x → q x ≠ q (edge i x)

private theorem flat_MetabelianProof_PaletteExtension_exists_fresh (hp : d + 1 ≤ p) (f : Fin d → Fin p) :
    ∃ c : Fin p, ∀ i, c ≠ f i := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset (Fin p)) ⊆ Finset.univ.image f := by
    intro c _
    obtain ⟨i, hi⟩ := h c
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem flat_MetabelianProof_PaletteExtension_extend_one (edge : Fin d → X → X) (hs : Symmetric edge)
    (hp : d + 1 ≤ p) (D : Set X) (q : X → Fin p) (hq : ProperOn edge D q)
    (z : X) : ∃ q' : X → Fin p, ProperOn edge (insert z D) q' ∧
      ∀ x ∈ D, q' x = q x := by
  classical
  by_cases hz : z ∈ D
  · exact ⟨q, by simpa only [Set.insert_eq_of_mem hz] using hq, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ := flat_MetabelianProof_PaletteExtension_exists_fresh hp (fun i => q (edge i z))
  let q' := Function.update q z c
  have hz' : q' z = c := Function.update_self _ _ _
  have hne (x : X) (hx : x ≠ z) : q' x = q x := Function.update_of_ne hx _ _
  refine ⟨q', ?_, fun x hx => hne x (fun h => hz (h ▸ hx))⟩
  intro i x hx hix hi
  by_cases hxz : x = z
  · subst x
    rw [hz', hne _ hi]
    exact hc i
  by_cases hixz : edge i x = z
  · obtain ⟨j, hj⟩ := hs i x hi
    rw [hixz] at hj
    rw [hixz, hz', hne _ hxz]
    exact ((hc j : c ≠ q (edge j z)).trans_eq (congrArg q hj)).symm
  · rw [hne _ hxz, hne _ hixz]
    exact hq i x ((Set.mem_insert_iff.mp hx).resolve_left hxz)
      ((Set.mem_insert_iff.mp hix).resolve_left hixz) hi

/-- Extend a proper partial coloring of a countable graph using one more color
than the maximum number of neighbors. -/
theorem extend_properOn [Countable X] [Nonempty X]
    (edge : Fin d → X → X) (hs : Symmetric edge) (hp : d + 1 ≤ p)
    (D : Set X) (q : X → Fin p) (hq : ProperOn edge D q) :
    ∃ q' : X → Fin p, Proper edge q' ∧ ∀ x ∈ D, q' x = q x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let Stage := {s : Set X × (X → Fin p) // ProperOn edge s.1 s.2}
  let s₀ : Stage := ⟨(D, q), hq⟩
  let step (n : ℕ) (s : Stage) := flat_MetabelianProof_PaletteExtension_extend_one edge hs hp s.val.1 s.val.2 s.prop (e n)
  let next (n : ℕ) (s : Stage) : Stage :=
    ⟨(insert (e n) s.val.1, (step n s).choose), (step n s).choose_spec.1⟩
  let S : ℕ → Stage := Nat.rec s₀ next
  have hDomain (n : ℕ) : (S (n+1)).val.1 = insert (e n) (S n).val.1 := rfl
  have hStable (n : ℕ) (v : X) (hv : v ∈ (S n).val.1) :
      (S (n+1)).val.2 v = (S n).val.2 v := (step n (S n)).choose_spec.2 v hv
  have hDom : Monotone (fun n => (S n).val.1) :=
    monotone_nat_of_le_succ fun n => by
      change (S n).val.1 ⊆ (S (n+1)).val.1
      rw [hDomain]
      exact Set.subset_insert _ _
  have hEq (n m : ℕ) (hnm : n ≤ m) (v : X) (hv : v ∈ (S n).val.1) :
      (S m).val.2 v = (S n).val.2 v :=
    Nat.le_induction rfl (fun r hnr ih => (hStable r v (hDom hnr hv)).trans ih) m hnm
  have occurs (v : X) : ∃ n, v ∈ (S n).val.1 := by
    obtain ⟨n, rfl⟩ := he v
    exact ⟨n+1, by rw [hDomain]; exact Set.mem_insert _ _⟩
  let q' (v : X) := (S (occurs v).choose).val.2 v
  have hq' (n : ℕ) (v : X) (hv : v ∈ (S n).val.1) : q' v = (S n).val.2 v := by
    let m := max n (occurs v).choose
    exact (hEq _ m (le_max_right _ _) v (occurs v).choose_spec).symm.trans
      (hEq n m (le_max_left _ _) v hv)
  refine ⟨q', ?_, fun v hv => hq' 0 v hv⟩
  intro i v hi
  let m := max (occurs v).choose (occurs (edge i v)).choose
  have hv : v ∈ (S m).val.1 := hDom (le_max_left _ _) (occurs v).choose_spec
  have hiv : edge i v ∈ (S m).val.1 := hDom (le_max_right _ _) (occurs (edge i v)).choose_spec
  rw [hq' m v hv, hq' m (edge i v) hiv]
  exact (S m).prop i v hv hiv hi

end LocalHirschHyperfinite.FiniteNeighborColoring

end

/- Source: MetabelianProof.PaletteLocality -/
section

set_option autoImplicit false
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X Y : Type*} {d p : ℕ}

/-- Four bit-compression rounds followed by greedy coloring on the compressed palette. -/
def fourRoundColor (edge : Fin d → X → X) (q : X → Fin p) : X → Fin (d+1) :=
  compress edge (bitCompress edge q)

def localRadius (d p : ℕ) : ℕ := compressedRadius d (bitPalette d p) + 1

theorem fourRoundColor_proper (edge : Fin d → X → X) (hs : Symmetric edge)
    {q : X → Fin p} (hq : Proper edge q) : Proper edge (fourRoundColor edge q) :=
  compress_proper edge hs (bitCompress_proper edge hq)

theorem fourRoundColor_local {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {q : X → Fin p} {q' : Y → Fin p} {x : X} {y : Y}
    (h : AgreeOnBall edge edge' q q' x y (localRadius d p)) :
    fourRoundColor edge q x = fourRoundColor edge' q' y :=
  compress_local edge edge' _ _ x y (agree_bitCompress h)

theorem fourRoundColor_measurable_family {A : Type*} [MeasurableSpace A]
    (edge : Fin d → X → X) {q : A → X → Fin p}
    (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => fourRoundColor edge (q a) x) :=
  compress_measurable_family edge (bitCompress_measurable_family edge hq) x

end LocalHirschHyperfinite.FiniteNeighborColoring

namespace MetabelianHyperfinite

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G : Type*} [Group G] {p : ℕ}

/-- Fixed enumeration of the moves for a Cayley graph layer. -/
def layerEnum (U : Finset G) : Fin U.card ≃ U :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm

def layerEdge (U : Finset G) (i : Fin U.card) (x : G) : G := (layerEnum U i).val * x

theorem layerEdge_symmetric (U : Finset G) (hU : ∀ a ∈ U, a⁻¹ ∈ U) :
    Symmetric (layerEdge U) := by
  intro i x _
  let a := layerEnum U i
  let j := (layerEnum U).symm ⟨a.val⁻¹, hU _ a.prop⟩
  refine ⟨j, ?_⟩
  unfold layerEdge
  rw [Equiv.apply_symm_apply]
  exact inv_mul_cancel_left a.val x

/-- Normalize a chart layer with a rule commuting with right translation. -/
def layerNormalize (U : Finset G) (q : G → Fin p) : G → Fin (U.card+1) :=
  fourRoundColor (layerEdge U) q

theorem follow_layerEdge (U : Finset G) (w : List (Fin U.card)) :
    ∃ t, PaletteWord.IsWord U w.length t ∧ ∀ x, follow (layerEdge U) w x = t*x := by
  induction w with
  | nil => exact ⟨1, PaletteWord.word_one U 0, fun x => (one_mul x).symm⟩
  | cons i w ih =>
    obtain ⟨t, ht, hx⟩ := ih
    let a := layerEnum U i
    have ha : PaletteWord.IsWord U 1 a.val :=
      ⟨[a.val], by simp, by simp [a.prop], by simp⟩
    exact ⟨t*a.val, PaletteWord.word_mul ht ha,
      fun x => by rw [follow, hx, layerEdge, mul_assoc]⟩

theorem layerNormalize_agree (U : Finset G) (q q' : G → Fin p) (x y : G)
    (h : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), q (t*x) = q' (t*y)) :
    layerNormalize U q x = layerNormalize U q' y := by
  apply fourRoundColor_local
  intro w hw
  obtain ⟨t, ht, hx⟩ := follow_layerEdge U w
  rw [hx, hx]
  exact h t ((PaletteWord.mem_ball _ _ _).mpr (PaletteWord.word_mono (fun _ h => h) hw ht))

theorem layerNormalize_right_mul (U : Finset G) (q : G → Fin p) (x g : G) :
    layerNormalize U (fun t => q (t*g)) x = layerNormalize U q (x*g) :=
  layerNormalize_agree U _ _ _ _ (fun t _ => congrArg q (mul_assoc t x g))

theorem layerNormalize_measurable_family {A : Type*} [MeasurableSpace A]
    (U : Finset G) {q : A → G → Fin p}
    (hq : ∀ x, Measurable (fun a => q a x)) (x : G) :
    Measurable (fun a => layerNormalize U (q a) x) :=
  fourRoundColor_measurable_family (layerEdge U) hq x

theorem layerProperOn_iff (U : Finset G) (D : Set G) (q : G → Fin p) :
    ProperOn (layerEdge U) D q ↔
      ∀ a ∈ U, a ≠ 1 → ∀ x ∈ D, a*x ∈ D → q x ≠ q (a*x) := by
  constructor
  · intro h a ha ha1 x hx hax
    let i := (layerEnum U).symm ⟨a,ha⟩
    have hi : layerEdge U i x = a*x := by simp [layerEdge, i]
    have hn : a*x ≠ x := fun e => ha1 (mul_right_cancel (e.trans (one_mul x).symm))
    exact hi ▸ h i x hx (hi.symm ▸ hax) (hi.symm ▸ hn)
  · intro h i x hx hix hi
    let a := layerEnum U i
    have ha : a.val ≠ 1 := by
      intro hh
      exact hi (show a.val*x = x by rw [hh, one_mul])
    exact h a.val a.prop ha x hx hix

/-- The output chart separates edges whose endpoints have all necessary input
coordinates in the proper part of the chart. -/
theorem layerNormalize_proper_on [Countable G] (U : Finset G)
    (hU : ∀ a ∈ U, a⁻¹ ∈ U) (hp : U.card+1 ≤ p)
    (D : Set G) (q : G → Fin p) (hq : ProperOn (layerEdge U) D q)
    {a x : G} (ha : a ∈ U) (ha1 : a ≠ 1)
    (hx : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), t*x ∈ D)
    (hax : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), t*(a*x) ∈ D) :
    layerNormalize U q x ≠ layerNormalize U q (a*x) := by
  have hs := layerEdge_symmetric U hU
  obtain ⟨q', hq', hEq⟩ := extend_properOn (layerEdge U) hs hp D q hq
  rw [layerNormalize_agree U q q' x x (fun t ht => (hEq _ (hx t ht)).symm),
      layerNormalize_agree U q q' (a*x) (a*x) (fun t ht => (hEq _ (hax t ht)).symm)]
  have hProper := fourRoundColor_proper (layerEdge U) hs hq'
  let i := (layerEnum U).symm ⟨a,ha⟩
  have hi : layerEdge U i x = a*x := by simp [layerEdge, i]
  have hn : a*x ≠ x := fun e => ha1 (mul_right_cancel (e.trans (one_mul x).symm))
  exact hi ▸ hProper i x (hi.symm ▸ hn)

end MetabelianHyperfinite

end

/- Source: MetabelianProof.PaletteRadius -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite.FiniteNeighborColoring

private theorem flat_MetabelianProof_PaletteRadius_n_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem flat_MetabelianProof_PaletteRadius_square_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n*n ≤ 2^n := by
  refine Nat.le_induction (by decide) (fun k hk ih => ?_) n hn
  rw [pow_succ]
  have hmul : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
  calc
    (k+1)*(k+1) = k*k+(k+k+1) := by ring
    _ ≤ k*k+k*k := Nat.add_le_add_left (by omega) _
    _ = (k*k)*2 := by ring
    _ ≤ 2^k*2 := Nat.mul_le_mul_right 2 ih

private theorem flat_MetabelianProof_PaletteRadius_step_of_exp_bound {m n : ℕ} (d : ℕ) (h : m ≤ 2^n) :
    bitPalette d m ≤ ((n+1)*2)^d := by
  simp only [bitPalette, binaryWidth]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 2
    (Nat.add_le_add_right (Nat.clog_le_of_le_pow h) 1)) _

private theorem flat_MetabelianProof_PaletteRadius_twice_power_succ (n : ℕ) : (2^n + 1)*2 ≤ 2^(n+2) := by
  have hpos : 0 < 2^n := by positivity
  rw [pow_add]
  change (2^n+1)*2 ≤ 2^n*4
  omega

set_option maxHeartbeats 1500000 in
/-- The local rule reads fewer than R+1 layers of the chart for a suitable
radius R whenever the initial palettes have a uniform double-exponential bound. -/
theorem exists_radius_for_double_exp (d b : ℕ) (M : ℕ → ℕ)
    (hM : ∀ R, M R ≤ 2^(2^(b*(R+1)))) :
    ∃ R : ℕ, compressedRadius d (M R) ≤ R := by
  let B₀ := 2*b+2
  let B₁ := (d*B₀+1)*2
  let B₂ := (d*(B₁+1)+1)*2
  let a := 4*(d+B₂+2)
  let t := 2^a
  let R := 2^t
  have ht : 1 ≤ t := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  have hR : 1 ≤ R := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  let L := b*(R+1)
  have hL : L+2 ≤ B₀*R := by
    dsimp [L,B₀]
    calc
      b*(R+1)+2 ≤ b*(R+R)+2*R :=
        Nat.add_le_add (Nat.mul_le_mul_left b (by omega)) (by omega)
      _ = (2*b+2)*R := by ring
  have h₁ : bitPalette d (M R) ≤ 2^(d*(L+2)) := by
    calc
      _ ≤ ((2^L+1)*2)^d := flat_MetabelianProof_PaletteRadius_step_of_exp_bound d (hM R)
      _ ≤ (2^(L+2))^d := Nat.pow_le_pow_left (flat_MetabelianProof_PaletteRadius_twice_power_succ L) _
      _ = 2^(d*(L+2)) := by rw [← pow_mul, Nat.mul_comm (L+2) d]
  have h₁a : (d*(L+2)+1)*2 ≤ 2^(B₁+t) := by
    calc
      _ ≤ (d*(B₀*R)+R)*2 :=
        Nat.mul_le_mul_right 2 (Nat.add_le_add (Nat.mul_le_mul_left d hL) hR)
      _ = B₁*R := by dsimp [B₁]; ring
      _ ≤ 2^B₁*2^t := Nat.mul_le_mul ((flat_MetabelianProof_PaletteRadius_n_le_two_pow _).trans' (Nat.le_succ _)) le_rfl
      _ = _ := (pow_add _ _ _).symm
  have h₂ : bitPalette d (bitPalette d (M R)) ≤ 2^(d*(B₁+t)) := by
    calc
      _ ≤ ((d*(L+2)+1)*2)^d := flat_MetabelianProof_PaletteRadius_step_of_exp_bound d h₁
      _ ≤ (2^(B₁+t))^d := Nat.pow_le_pow_left h₁a _
      _ = 2^(d*(B₁+t)) := by rw [← pow_mul, Nat.mul_comm (B₁+t) d]
  have h₂a : (d*(B₁+t)+1)*2 ≤ 2^(B₂+a) := by
    have hbt : B₁+t ≤ (B₁+1)*t := by
      have hh := Nat.mul_le_mul_left B₁ ht
      rw [Nat.mul_one] at hh
      rw [Nat.add_mul, one_mul]
      omega
    calc
      _ ≤ (d*((B₁+1)*t)+t)*2 :=
        Nat.mul_le_mul_right 2 (Nat.add_le_add (Nat.mul_le_mul_left d hbt) ht)
      _ = B₂*t := by dsimp [B₂]; ring
      _ ≤ 2^B₂*2^a := Nat.mul_le_mul ((flat_MetabelianProof_PaletteRadius_n_le_two_pow _).trans' (Nat.le_succ _)) le_rfl
      _ = _ := (pow_add _ _ _).symm
  have h₃ : bitPalette d (bitPalette d (bitPalette d (M R))) ≤ 2^(d*(B₂+a)) := by
    calc
      _ ≤ ((d*(B₁+t)+1)*2)^d := flat_MetabelianProof_PaletteRadius_step_of_exp_bound d h₂
      _ ≤ (2^(B₂+a))^d := Nat.pow_le_pow_left h₂a _
      _ = 2^(d*(B₂+a)) := by rw [← pow_mul, Nat.mul_comm (B₂+a) d]
  have ha : d*(B₂+a)+2 ≤ t := by
    have hd : d+d+1 ≤ a := by dsimp [a]; omega
    have hb : B₂ ≤ a := by dsimp [a]; omega
    have ha₂ : 2 ≤ a := by dsimp [a]; omega
    have ha₄ : 4 ≤ a := by dsimp [a]; omega
    calc
      d*(B₂+a)+2 ≤ d*(a+a)+a :=
        Nat.add_le_add (Nat.mul_le_mul_left d (Nat.add_le_add_right hb _)) ha₂
      _ = (d+d+1)*a := by ring
      _ ≤ a*a := Nat.mul_le_mul_right a hd
      _ ≤ t := flat_MetabelianProof_PaletteRadius_square_le_two_pow ha₄
  refine ⟨R,?_⟩
  let n := d*(B₂+a)
  have hplus : 2^n+3 ≤ 2^(n+2) := by
    have hpos : 0 < 2^n := by positivity
    rw [pow_add]
    change 2^n+3 ≤ 2^n*4
    omega
  calc
    compressedRadius d (M R) ≤ 2^n+3 := Nat.add_le_add_right h₃ _
    _ ≤ 2^(n+2) := hplus
    _ ≤ R := Nat.pow_le_pow_right (by decide) ha

theorem bitPalette_mono {d e p q : ℕ} (hd : d ≤ e) (hp : p ≤ q) :
    bitPalette d p ≤ bitPalette e q := by
  unfold bitPalette binaryWidth
  exact (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right 2 (Nat.add_le_add_right (Nat.clog_mono_right 2 hp) 1)) d).trans
    (Nat.pow_le_pow_right (by positivity) hd)

theorem localRadius_mono {d e p q : ℕ} (hd : d ≤ e) (hp : p ≤ q) :
    localRadius d p ≤ localRadius e q := by
  unfold localRadius compressedRadius
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (bitPalette_mono hd (bitPalette_mono hd (bitPalette_mono hd (bitPalette_mono hd hp)))) 3) 1

open MetabelianHyperfinite.PaletteScale (tripleExp)

private theorem flat_MetabelianProof_PaletteRadius_bitPalette_tripleExp_bound {m L : ℕ} (d : ℕ) (hm : m ≤ tripleExp L) :
    bitPalette d m ≤ 2^(2^(d+L+2)) := by
  have hsum : 2^L + 2 ≤ (2 : ℕ)^(L+2) := by
    have hpos : 1 ≤ (2 : ℕ)^L := Nat.one_le_pow _ _ (by decide)
    rw [pow_add]
    omega
  have hmul : d*(2^L+2) ≤ (2 : ℕ)^(d+L+2) := by
    calc
      _ ≤ 2^d*2^(L+2) := Nat.mul_le_mul ((Nat.le_succ d).trans (flat_MetabelianProof_PaletteRadius_n_le_two_pow d)) hsum
      _ = _ := by rw [← pow_add, Nat.add_assoc]
  calc
    bitPalette d m ≤ ((2^(2^L)+1)*2)^d := flat_MetabelianProof_PaletteRadius_step_of_exp_bound d hm
    _ ≤ (2^(2^L+2))^d := Nat.pow_le_pow_left (flat_MetabelianProof_PaletteRadius_twice_power_succ (2^L)) _
    _ = 2^(d*(2^L+2)) := by rw [← pow_mul, Nat.mul_comm (2^L+2) d]
    _ ≤ 2^(2^(d+L+2)) := Nat.pow_le_pow_right (by decide) hmul

/-- The four-round rule has a radius leaving any prescribed margin when the
input palette is bounded by a triple exponential. -/
theorem exists_radius_for_triple_exp (d b margin : ℕ) (M : ℕ → ℕ)
    (hM : ∀ R, M R ≤ tripleExp (b*(R+1))) :
    ∃ R, margin + localRadius d (M R) ≤ R := by
  obtain ⟨N, hN⟩ := exists_radius_for_double_exp d (b*(margin+2)+d+2)
    (fun n => bitPalette d (M (n+margin+1))) (by
      intro n
      let L := b*(n+margin+1+1)
      have hn : 1 ≤ n+1 := by omega
      have hbound : d+L+2 ≤ (b*(margin+2)+d+2)*(n+1) := by
        dsimp [L]
        have hnm : n+margin+1+1 ≤ (margin+2)*(n+1) := by
          rw [Nat.mul_add, mul_one]
          have hmul : n ≤ (margin+2)*n := by
            simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ margin+2 by omega)
          omega
        calc
          _ = b*(n+margin+1+1)+(d+2) := by ring
          _ ≤ b*((margin+2)*(n+1))+(d+2)*(n+1) := Nat.add_le_add
            (Nat.mul_le_mul_left b hnm) (by
              simpa only [mul_one] using Nat.mul_le_mul_left (d+2) hn)
          _ = _ := by ring
      exact (flat_MetabelianProof_PaletteRadius_bitPalette_tripleExp_bound d (hM (n+margin+1))).trans
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hbound)))
  refine ⟨N+margin+1, ?_⟩
  rw [localRadius]
  omega

end LocalHirschHyperfinite.FiniteNeighborColoring

end

/- Source: MetabelianProof.PaletteCharts -/
section

set_option autoImplicit false
noncomputable section

open scoped Pointwise

namespace LocalHirschHyperfinite.ChartModel

open FiniteNeighborColoring
open MetabelianHyperfinite

variable {G : Type*} [Group G] [Countable G]

def symmetrizeLayer (j : Layer G) : Finset G := by
  classical
  exact j.val ∪ j.val⁻¹

theorem subset_symmetrizeLayer (j : Layer G) : j.val ⊆ symmetrizeLayer j := by
  classical
  exact Finset.subset_union_left

theorem symmetrizeLayer_inv (j : Layer G) (a : G) (ha : a ∈ symmetrizeLayer j) :
    a⁻¹ ∈ symmetrizeLayer j := by
  classical
  simp only [symmetrizeLayer, Finset.mem_union, Finset.mem_inv] at ha ⊢
  rcases ha with ha | ⟨b,hb,hba⟩
  · exact Or.inr ⟨a,ha,rfl⟩
  · exact Or.inl (by rw [← hba, inv_inv]; exact hb)

theorem symmetrizeLayer_card (j : Layer G) : (symmetrizeLayer j).card ≤ 2*j.val.card := by
  classical
  have h := Finset.card_union_le j.val j.val⁻¹
  simpa only [symmetrizeLayer, Finset.card_inv, two_mul] using h

def Raw (p : Layer G → ℕ) := (j : Layer G) → G → Fin (p j)

private theorem flat_MetabelianProof_PaletteCharts_symmetrizeLayer_card_le_palette (j : Layer G) :
    (symmetrizeLayer j).card + 1 ≤ max 0 (2*j.val.card) + 1 :=
  Nat.succ_le_succ ((symmetrizeLayer_card j).trans (le_max_right _ _))

def normalized {p : Layer G → ℕ} (q : Raw p) : Patterns (fun _ : Layer G => 0) :=
  fun a => Fin.castLE (flat_MetabelianProof_PaletteCharts_symmetrizeLayer_card_le_palette a.1)
    (layerNormalize (symmetrizeLayer a.1) (q a.1) a.2)

def SiteRadius (p : Layer G → ℕ) (j : Layer G) : ℕ :=
  localRadius (symmetrizeLayer j).card (p j)

theorem normalized_agree {p : Layer G → ℕ} (q q' : Raw p) (j : Layer G) (x y : G)
    (h : ∀ t ∈ PaletteWord.ball (symmetrizeLayer j) (SiteRadius p j), q j (t*x) = q' j (t*y)) :
    normalized q (j,x) = normalized q' (j,y) := by
  apply congrArg (Fin.castLE (flat_MetabelianProof_PaletteCharts_symmetrizeLayer_card_le_palette j))
  exact layerNormalize_agree _ _ _ _ _ h

variable {K : Finset G} {d : ℕ}

def Rules.activeLayers (r : Rules (fun _ : Layer G => 0) K d) : Finset (Layer G) := by
  classical
  exact r.W.image Prod.fst

theorem Rules.mem_activeLayers (r : Rules (fun _ : Layer G => 0) K d) {j : Layer G} :
    j ∈ r.activeLayers ↔ ∃ x : G, (j,x) ∈ r.W := by
  classical
  simp only [Rules.activeLayers, Finset.mem_image]
  constructor
  · rintro ⟨⟨j',x⟩,hx,rfl⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨(j,x),hx,rfl⟩

def Rules.shiftSites (r : Rules (fun _ : Layer G => 0) K d) (T : Finset G) (j : Layer G) :
    Finset G := by
  classical
  exact ((r.W.filter fun a => a.1 = j).image Prod.snd) * T

theorem Rules.mem_shiftSites (r : Rules (fun _ : Layer G => 0) K d)
    {T : Finset G} {j : Layer G} {v : G} :
    v ∈ r.shiftSites T j ↔ ∃ x, (j,x) ∈ r.W ∧ ∃ g ∈ T, x*g = v := by
  classical
  simp only [Rules.shiftSites, Finset.mem_mul, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨_, x⟩, ⟨hx,rfl⟩,rfl⟩, g, hg, rfl⟩
    exact ⟨x,hx,g,hg,rfl⟩
  · rintro ⟨x,hx,g,hg,rfl⟩
    exact ⟨x,⟨(j,x),⟨hx,rfl⟩,rfl⟩,g,hg,rfl⟩

def Rules.readSites (r : Rules (fun _ : Layer G => 0) K d) (p : Layer G → ℕ)
    (T : Finset G) (j : Layer G) : Finset G := by
  classical
  exact PaletteWord.ball (symmetrizeLayer j) (SiteRadius p j) * r.shiftSites T j

/-- A single bounded word chart contains all raw coordinates of the finite
rule under any of the listed right translations. -/
theorem Rules.exists_readSites_radius (r : Rules (fun _ : Layer G => 0) K d)
    (S T : Finset G) (hT : T ⊆ S) (hV : r.V ⊆ S)
    (hW : ∀ a ∈ r.W, a.2 ∈ S) (hLayers : ∀ j ∈ r.activeLayers, symmetrizeLayer j ⊆ S)
    (p : ℕ → Layer G → ℕ) (b : ℕ)
    (hp : ∀ R, ∀ j ∈ r.activeLayers, p R j ≤ PaletteScale.tripleExp (b*(R+1))) :
    ∃ R : ℕ, 2 ≤ R ∧ r.V ⊆ PaletteWord.ball S R ∧
      ∀ j, r.readSites (p R) T j ⊆ PaletteWord.ball S R := by
  classical
  obtain ⟨R,hR⟩ := exists_radius_for_triple_exp S.card b 2
    (fun n => PaletteScale.tripleExp (b*(n+1))) (fun _ => le_rfl)
  have hR2 : 2 ≤ R := by omega
  have oneLetter {v : G} (hv : v ∈ S) : PaletteWord.IsWord S 1 v :=
    ⟨[v], by simp, by simp [hv], by simp⟩
  refine ⟨R,hR2,?_,?_⟩
  · intro v hv
    exact (PaletteWord.mem_ball _ _ _).mpr
      (PaletteWord.word_mono (fun _ h => h) (by omega) (oneLetter (hV hv)))
  · intro j v hv
    obtain ⟨t,ht,x,hx,rfl⟩ := Finset.mem_mul.mp hv
    obtain ⟨w,hw,g,hg,rfl⟩ := r.mem_shiftSites.mp hx
    have hj := r.mem_activeLayers.mpr ⟨w,hw⟩
    have hjs := hLayers j hj
    have hd := Finset.card_le_card hjs
    have hl := localRadius_mono hd (hp R j hj)
    have hm : SiteRadius (p R) j + (1+1) ≤ R := by
      unfold SiteRadius
      omega
    have ht' := PaletteWord.word_mono hjs le_rfl ((PaletteWord.mem_ball _ _ _).mp ht)
    have hw' := oneLetter (hW _ hw)
    have hg' := oneLetter (hT hg)
    exact (PaletteWord.mem_ball _ _ _).mpr
      (PaletteWord.word_mono (fun _ h => h) hm (PaletteWord.word_mul ht' (PaletteWord.word_mul hw' hg')))

theorem Rules.exists_matching_chart (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} (T : Finset G) (D : Set G) (q : Raw p)
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) D (q j))
    (hDomain : ∀ j, (r.readSites p T j : Set G) ⊆ D) :
    ∃ z : Space (fun _ : Layer G => 0), ∀ j v, v ∈ r.shiftSites T j →
      z.val (j,v) = normalized q (j,v) := by
  classical
  apply extend_patterns
  intro j a ha x hx hax
  have ha1 : a ≠ 1 := fun h => j.prop (h ▸ ha)
  obtain ⟨v,hv,_⟩ := r.mem_shiftSites.mp hx
  have hj : j ∈ r.activeLayers := r.mem_activeLayers.mpr ⟨v,hv⟩
  have hc := layerNormalize_proper_on (symmetrizeLayer j) (symmetrizeLayer_inv j) (hp j hj)
    D (q j) (hProper j hj) (subset_symmetrizeLayer j ha) ha1
    (fun t ht => hDomain j (Finset.mem_mul.mpr ⟨t,ht,x,hx,rfl⟩))
    (fun t ht => hDomain j (Finset.mem_mul.mpr ⟨t,ht,a*x,hax,rfl⟩))
  intro h
  apply hc
  apply Fin.ext
  exact (congrArg Fin.val h).symm

/-- A total evaluation of the finite chart rule. Every matching proper chart
determines the same output. -/
def Rules.evaluate (r : Rules (fun _ : Layer G => 0) K d)
    (pattern : (a : ↥r.W) → Palette (fun _ : Layer G => 0) a.val.1) : Fin (d+1) × G := by
  classical
  let P := ∃ z : Space (fun _ : Layer G => 0), ∀ a : ↥r.W, z.val a.val = pattern a
  exact if h : P then (r.color h.choose, r.normalizer h.choose) else (0, 1)

theorem Rules.evaluate_eq (r : Rules (fun _ : Layer G => 0) K d)
    (pattern : (a : ↥r.W) → Palette (fun _ : Layer G => 0) a.val.1)
    (z : Space (fun _ : Layer G => 0)) (hz : ∀ a : ↥r.W, z.val a.val = pattern a) :
    r.evaluate pattern = (r.color z, r.normalizer z) := by
  classical
  unfold Rules.evaluate
  have hP : ∃ q : Space (fun _ : Layer G => 0), ∀ a : ↥r.W, q.val a.val = pattern a := ⟨z,hz⟩
  rw [dif_pos hP]
  obtain ⟨hc, hm⟩ := r.read hP.choose z fun a ha =>
    (hP.choose_spec ⟨a,ha⟩).trans (hz ⟨a,ha⟩).symm
  exact Prod.ext hc hm

def Rules.evaluateRaw (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} (q : Raw p) : Fin (d+1) × G :=
  r.evaluate (fun a => normalized q a.val)

theorem Rules.evaluateRaw_measurable {X : Type*} [MeasurableSpace X]
    (r : Rules (fun _ : Layer G => 0) K d) [MeasurableSpace G] [MeasurableSingletonClass G]
    {p : Layer G → ℕ} {q : X → Raw p}
    (hq : ∀ j x, Measurable (fun a => q a j x)) :
    Measurable (fun a => r.evaluateRaw (q a)) := by
  classical
  apply (measurable_of_countable r.evaluate).comp (measurable_pi_lambda _ ?_)
  intro a
  exact (measurable_of_countable (Fin.castLE (flat_MetabelianProof_PaletteCharts_symmetrizeLayer_card_le_palette a.val.1))).comp
    (layerNormalize_measurable_family (symmetrizeLayer a.val.1)
      (q := fun y => q y a.val.1) (hq a.val.1) a.val.2)

theorem Rules.evaluateRaw_normalizer_mem (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} {T : Finset G} (hT : (1 : G) ∈ T)
    (D : Set G) (q : Raw p)
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) D (q j))
    (hDomain : ∀ j, (r.readSites p T j : Set G) ⊆ D) :
    (r.evaluateRaw q).2 ∈ r.V := by
  obtain ⟨z, hz⟩ := r.exists_matching_chart T D q hp hProper hDomain
  have he := r.evaluate_eq (fun a => normalized q a.val) z (fun a => by
    apply hz
    exact r.mem_shiftSites.mpr ⟨a.val.2,a.prop,1,hT,mul_one _⟩)
  change (r.evaluate (fun a => normalized q a.val)).2 ∈ r.V
  rw [he]
  exact r.normalizer_mem z

/-- Local chart agreement transfers equality of rule colors to equality of
normalized sites on the two charts. -/
theorem Rules.evaluateRaw_equivariant (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} {T : Finset G} (hT : (1 : G) ∈ T)
    (D : Set G) (q q' : Raw p)
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) D (q j))
    (hDomain : ∀ j, (r.readSites p T j : Set G) ⊆ D)
    {g : G} (hg : g ∈ K) (hgT : g ∈ T)
    (hLink : ∀ (a : Addr G), a ∈ r.W →
      ∀ t ∈ PaletteWord.ball (symmetrizeLayer a.1) (SiteRadius p a.1),
        q a.1 (t*(a.2*g)) = q' a.1 (t*a.2))
    (hColor : (r.evaluateRaw q).1 = (r.evaluateRaw q').1) :
    (r.evaluateRaw q').2 * g = (r.evaluateRaw q).2 := by
  obtain ⟨z, hz⟩ := r.exists_matching_chart T D q hp hProper hDomain
  have he : r.evaluateRaw q = (r.color z, r.normalizer z) :=
    r.evaluate_eq _ z (fun a => by
      apply hz
      exact r.mem_shiftSites.mpr ⟨a.val.2,a.prop,1,hT,mul_one _⟩)
  have he' : r.evaluateRaw q' = (r.color (g • z), r.normalizer (g • z)) :=
    r.evaluate_eq _ (g • z) (fun a => by
      rw [smul_val, hz _ _ (r.mem_shiftSites.mpr ⟨a.val.2,a.prop,g,hgT,rfl⟩)]
      exact normalized_agree q q' a.val.1 (a.val.2*g) a.val.2 (hLink _ a.prop))
  rw [he, he'] at hColor ⊢
  exact r.equivariant z g hg hColor

end LocalHirschHyperfinite.ChartModel

end

/- Source: MetabelianProof.CoverPalettePlan -/
section

set_option autoImplicit false
noncomputable section

open scoped Pointwise
open Set

namespace LocalHirschHyperfinite.ChartModel

open MetabelianHyperfinite

variable {Γ : Type*} [Group Γ] [Countable Γ] {K : Finset Γ} {d : ℕ}

private def Rules.flat_MetabelianProof_CoverPalettePlan_basicMoves (r : Rules (fun _ : Layer Γ => 0) K d) : Finset Γ := by
  classical
  exact K ∪ r.V ∪ r.W.image Prod.snd ∪ r.activeLayers.biUnion symmetrizeLayer

/-- A common finite word alphabet containing all observed layers, all sites
of the chart rule, and the test moves. -/
def Rules.chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) : Finset Γ := by
  classical
  exact insert 1 (r.flat_MetabelianProof_CoverPalettePlan_basicMoves ∪ r.flat_MetabelianProof_CoverPalettePlan_basicMoves⁻¹)

theorem Rules.one_mem_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    1 ∈ r.chartMoves := by
  classical
  exact Finset.mem_insert_self _ _

theorem Rules.chartMoves_inv (r : Rules (fun _ : Layer Γ => 0) K d) :
    ∀ ⦃t⦄, t ∈ r.chartMoves → t⁻¹ ∈ r.chartMoves := by
  classical
  intro t ht
  simp only [Rules.chartMoves, Finset.mem_insert, Finset.mem_union, Finset.mem_inv] at ht ⊢
  rcases ht with rfl | h | ⟨u,hu,hut⟩
  · exact Or.inl inv_one
  · exact Or.inr (Or.inr ⟨t,h,rfl⟩)
  · exact Or.inr (Or.inl (by rw [← hut,inv_inv]; exact hu))

private theorem Rules.flat_MetabelianProof_CoverPalettePlan_basicMoves_subset (r : Rules (fun _ : Layer Γ => 0) K d) :
    r.flat_MetabelianProof_CoverPalettePlan_basicMoves ⊆ r.chartMoves := by
  classical
  intro v hv
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)

theorem Rules.K_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    K ⊆ r.chartMoves := by
  classical
  intro v hv
  exact r.flat_MetabelianProof_CoverPalettePlan_basicMoves_subset (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))

theorem Rules.V_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    r.V ⊆ r.chartMoves := by
  classical
  intro v hv
  exact r.flat_MetabelianProof_CoverPalettePlan_basicMoves_subset (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))

theorem Rules.W_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    ∀ a ∈ r.W, a.2 ∈ r.chartMoves := by
  classical
  intro a ha
  exact r.flat_MetabelianProof_CoverPalettePlan_basicMoves_subset (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ ha)))

theorem Rules.layer_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    ∀ j ∈ r.activeLayers, symmetrizeLayer j ⊆ r.chartMoves := by
  classical
  intro j hj v hv
  exact r.flat_MetabelianProof_CoverPalettePlan_basicMoves_subset (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hv⟩))

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
variable {A : Subgroup G} [A.Normal]

/-- The geometric chart radius and seed alphabet are fixed before the
horizontal word-length budget for coloring it. -/
structure HorizontalPlan (r : Rules (fun _ : Layer Γ => 0) K d)
    (A : Subgroup G) (L : ProperIntegerLength G) (σ : Γ → G) (slope : ℕ)
    (X : Type*) [MulAction G X] [MeasurableSpace X] where
  R : ℕ
  Rlarge : 2 ≤ R
  p : ℕ
  p_pos : 1 ≤ p
  p_layer : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card+1 ≤ p
  ruleSites : r.V ⊆ PaletteWord.ball r.chartMoves R
  readSites : ∀ j, r.readSites (fun _ => p) K j ⊆ PaletteWord.ball r.chartMoves R
  seed : ∀ M : ℕ, ∃ c : X → Fin p, Measurable c ∧
    ∀ x : X, ∀ u ∈ r.chartMoves, ¬ moveRel (A : Set G) x (σ u • x) →
      ∀ a ∈ horizontalWordBall A L (slope*(R+1)) M,
      ∀ b ∈ horizontalWordBall A L (slope*(R+1)) M,
        c x ≠ c (b • (σ u • (a • x)))

theorem HorizontalPlan.R_ge_one {r : Rules (fun _ : Layer Γ => 0) K d}
    {L : ProperIntegerLength G} {σ : Γ → G} {slope : ℕ}
    (P : HorizontalPlan r A L σ slope X) : 1 ≤ P.R :=
  (by decide : 1 ≤ 2).trans P.Rlarge

private theorem flat_MetabelianProof_CoverPalettePlan_tripleExp_mono : Monotone PaletteScale.tripleExp := by
  intro a b hab
  unfold PaletteScale.tripleExp
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) hab))

private theorem flat_MetabelianProof_CoverPalettePlan_le_tripleExp (a : ℕ) : a ≤ PaletteScale.tripleExp a := by
  unfold PaletteScale.tripleExp
  exact (Nat.lt_two_pow_self (n := a)).le.trans ((Nat.lt_two_pow_self (n := 2^a)).le.trans
    (Nat.lt_two_pow_self (n := 2^(2^a))).le)

attribute [local instance] Classical.propDecidable in
theorem Rules.exists_horizontalPlan [StandardBorelSpace X] [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (r : Rules (fun _ : Layer Γ => 0) K d) (L : ProperIntegerLength G)
    (σ : Γ → G) (slope : ℕ) : Nonempty (HorizontalPlan r A L σ slope X) := by
  classical
  let M := r.chartMoves.image σ
  let S := insert 1 (M ∪ M⁻¹)
  have hS : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_inv] at hg ⊢
    rcases hg with rfl | h | ⟨u,hu,hug⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨g,h,rfl⟩)
    · exact Or.inr (Or.inl (by rw [← hug,inv_inv]; exact hu))
  obtain ⟨B,hB,hcolors⟩ := horizontalPaletteExplicit (X := X) A L S hS
  let b := B*(slope+1) + r.chartMoves.card+1
  let p (R : ℕ) := PaletteScale.tripleExp (b*(R+1))
  obtain ⟨R,hR,hRV,hRD⟩ := r.exists_readSites_radius r.chartMoves K
    r.K_subset_chartMoves r.V_subset_chartMoves r.W_subset_chartMoves r.layer_subset_chartMoves
    (fun R _ => p R) b (fun _ _ _ => le_rfl)
  have hbig : b ≤ p R :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (flat_MetabelianProof_CoverPalettePlan_le_tripleExp _)
  refine ⟨⟨R,hR,p R,by dsimp [b] at hbig; omega,?_,hRV,hRD,?_⟩⟩
  · intro j hj
    have hcard := Finset.card_le_card (r.layer_subset_chartMoves j hj)
    dsimp [b] at hbig
    omega
  · intro m
    obtain ⟨c,hm,hc⟩ := hcolors (slope*(R+1)) m
    have hle : B*(slope*(R+1)+1) ≤ b*(R+1) := by
      have h₁ : slope*(R+1)+1 ≤ (slope+1)*(R+1) := by
        rw [Nat.add_mul,one_mul]
        omega
      have h₂ : B*(slope+1) ≤ b := by dsimp [b]; omega
      calc
        _ ≤ B*((slope+1)*(R+1)) := Nat.mul_le_mul_left _ h₁
        _ = (B*(slope+1))*(R+1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ h₂
    let inc := Fin.castLE (flat_MetabelianProof_CoverPalettePlan_tripleExp_mono hle)
    refine ⟨inc ∘ c,(measurable_of_countable inc).comp hm,?_⟩
    intro x u hu ih a ha b hb hEq
    have hu' : σ u ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem σ hu))
    apply hc x (σ u) hu' ih a ha b hb
    apply Fin.ext
    exact congrArg (fun y : Fin (p R) => y.val) hEq

end LocalHirschHyperfinite.ChartModel

end

/- Source: MetabelianProof.RecursiveCombinatorics -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X I : Type*}

/-- A partial equivalence relation. Its domain is read from the diagonal. -/
structure Row (X : Type*) where
  rel : X → X → Prop
  symm : ∀ ⦃x y⦄, rel x y → rel y x
  trans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z

namespace Row

def assigned (R : Row X) (x : X) : Prop := R.rel x x

theorem left_assigned (R : Row X) {x y : X} (h : R.rel x y) : R.assigned x :=
  R.trans h (R.symm h)

theorem right_assigned (R : Row X) {x y : X} (h : R.rel x y) : R.assigned y :=
  R.left_assigned (R.symm h)

def empty : Row X where
  rel := fun _ _ => False
  symm := by intro _ _ h; exact h
  trans := by intro _ _ _ h _; exact h

def diagonal : Row X where
  rel := Eq
  symm := by intro _ _ h; exact h.symm
  trans := by intro _ _ _ h h'; exact h.trans h'

theorem diagonal_assigned (x : X) : (diagonal : Row X).assigned x := rfl

/-- Classes already assigned in the old row stay exactly as they were. -/
def Frozen (R S : Row X) : Prop :=
  R.rel ≤ S.rel ∧ ∀ ⦃x y⦄, R.assigned x → S.rel x y → R.rel x y

theorem Frozen.refl (R : Row X) : R.Frozen R := by
  exact ⟨le_rfl, by intro _ _ _ h; exact h⟩

theorem Frozen.trans {R S T : Row X} (hRS : R.Frozen S) (hST : S.Frozen T) :
    R.Frozen T := by
  refine ⟨hRS.1.trans hST.1, ?_⟩
  intro x y hx hxy
  exact hRS.2 hx (hST.2 (hRS.1 x x hx) hxy)

theorem Frozen.assigned_mono {R S : Row X} (h : R.Frozen S) {x : X}
    (hx : R.assigned x) : S.assigned x := h.1 x x hx

/-- Add the new row on the points still unassigned in the old one. -/
def append (R S : Row X) : Row X where
  rel x y := R.rel x y ∨ ¬R.assigned x ∧ ¬R.assigned y ∧ S.rel x y
  symm := by
    intro x y h
    rcases h with h | ⟨hx, hy, hxy⟩
    · exact Or.inl (R.symm h)
    · exact Or.inr ⟨hy, hx, S.symm hxy⟩
  trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨hx, hy, hxy⟩ <;>
      rcases hyz with hyz | ⟨hy', hz, hyz⟩
    · exact Or.inl (R.trans hxy hyz)
    · exact (hy' (R.right_assigned hxy)).elim
    · exact (hy (R.left_assigned hyz)).elim
    · exact Or.inr ⟨hx, hz, S.trans hxy hyz⟩

theorem frozen_append (R S : Row X) : R.Frozen (R.append S) := by
  refine ⟨fun _ _ h => Or.inl h, ?_⟩
  intro x y hx h
  rcases h with h | ⟨hx', _, _⟩
  · exact h
  · exact (hx' hx).elim

theorem assigned_append (R S : Row X) (x : X) :
    (R.append S).assigned x ↔ R.assigned x ∨ S.assigned x := by
  change R.assigned x ∨ ¬R.assigned x ∧ ¬R.assigned x ∧ S.assigned x ↔ _
  by_cases hx : R.assigned x <;> simp [hx]

/-- Insert the newly assigned classes of an input row into its carrier. -/
def insertInput (carrier newInput : Row X) : Row X :=
  carrier.append newInput

theorem insertInput_assigned_iff {oldInput newInput carrier : Row X}
    (hGrow : oldInput.Frozen newInput)
    (hDom : ∀ x, carrier.assigned x ↔ oldInput.assigned x) (x : X) :
    (carrier.insertInput newInput).assigned x ↔ newInput.assigned x := by
  rw [insertInput, assigned_append, hDom x, or_iff_right_of_imp]
  exact hGrow.assigned_mono

theorem insertInput_contains {oldInput newInput carrier : Row X}
    (hGrow : oldInput.Frozen newInput)
    (hDom : ∀ x, carrier.assigned x ↔ oldInput.assigned x)
    (hContains : oldInput.rel ≤ carrier.rel) :
    newInput.rel ≤ (carrier.insertInput newInput).rel := by
  intro x y hxy
  by_cases hx : carrier.assigned x
  · exact Or.inl (hContains x y (hGrow.2 ((hDom x).mp hx) hxy))
  · have hy : ¬carrier.assigned y := by
      intro hy
      exact hx ((hDom x).mpr (oldInput.right_assigned (hGrow.2
        ((hDom y).mp hy) (newInput.symm hxy))))
    exact Or.inr ⟨hx, hy, hxy⟩

end Row

/-- The carrier saturation of the seed, followed by alternating moves and
carrier saturations. The first coordinate names a seed cell. -/
def wave (B : X → X → Prop) (R : Row X) (S : X → X → Prop) :
    ℕ → X → X → Prop
  | 0, p, x => ∃ z, S p z ∧ R.rel z x
  | i + 1, p, x => ∃ z y, wave B R S i p z ∧ B z y ∧ R.rel y x

theorem wave_saturated (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {i : ℕ} {p x y : X} (hx : wave B R S i p x) (hxy : R.rel x y) :
    wave B R S i p y := by
  cases i with
  | zero =>
    obtain ⟨z, hs, hr⟩ := hx
    exact ⟨z, hs, R.trans hr hxy⟩
  | succ i =>
    obtain ⟨z, v, hz, hb, hr⟩ := hx
    exact ⟨z, v, hz, hb, R.trans hr hxy⟩

theorem wave_assigned (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {i : ℕ} {p x : X} (h : wave B R S i p x) : R.assigned x := by
  cases i with
  | zero =>
    obtain ⟨_, _, h⟩ := h
    exact R.right_assigned h
  | succ i =>
    obtain ⟨_, _, _, _, h⟩ := h
    exact R.right_assigned h

theorem wave_step (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {i : ℕ} {p x y : X} (hx : wave B R S i p x) (hxy : B x y) (hy : R.assigned y) :
    wave B R S (i + 1) p y :=
  ⟨x, y, hx, hxy, hy⟩

theorem wave_mono (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    (hB : ∀ x, B x x) {i i' : ℕ} (h : i ≤ i') :
    ∀ p x, wave B R S i p x → wave B R S i' p x := by
  induction h with
  | refl => exact fun _ _ hx => hx
  | @step i' h ih =>
    intro p x hx
    exact wave_step B R S (ih p x hx) (hB x) (wave_assigned B R S (ih p x hx))

theorem wave_seed_congr (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {p q : X} (hS : ∀ z, S p z ↔ S q z) (i : ℕ) (x : X) :
    wave B R S i p x ↔ wave B R S i q x := by
  induction i generalizing x with
  | zero => simp only [wave, hS]
  | succ i ih => simp only [wave, ih]

/-- A wave relation whose intersecting columns are identical. -/
def Coherent (W : X → X → Prop) : Prop :=
  ∀ ⦃p q x⦄, W p x → W q x → ∀ y, W p y ↔ W q y

/-- The partial equivalence relation on the union of the wave columns. -/
def waveRow (W : X → X → Prop) (hW : Coherent W) : Row X where
  rel x y := ∃ p, W p x ∧ W p y
  symm := by
    rintro x y ⟨p, hx, hy⟩
    exact ⟨p, hy, hx⟩
  trans := by
    rintro x y z ⟨p, hx, hy⟩ ⟨q, hy', hz⟩
    exact ⟨p, hx, (hW hy hy' z).mpr hz⟩

/-- Merge entire carrier classes contained in a wave column. -/
def merge (R : Row X) (W : X → X → Prop) (hW : Coherent W)
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y) : Row X where
  rel x y := R.rel x y ∨ (waveRow W hW).rel x y
  symm := by
    intro _ _ h
    exact h.elim (fun h => Or.inl (R.symm h)) (fun h => Or.inr ((waveRow W hW).symm h))
  trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨p, hpx, hpy⟩ <;> rcases hyz with hyz | ⟨q, hqy, hqz⟩
    · exact Or.inl (R.trans hxy hyz)
    · exact Or.inr ⟨q, hSat hqy (R.symm hxy), hqz⟩
    · exact Or.inr ⟨p, hpx, hSat hpy hyz⟩
    · exact Or.inr ⟨p, hpx, (hW hpy hqy z).mpr hqz⟩

theorem le_merge (R : Row X) (W : X → X → Prop) (hW : Coherent W)
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y) :
    R.rel ≤ (merge R W hW hSat).rel := fun _ _ h => Or.inl h

theorem assigned_merge (R : Row X) (W : X → X → Prop) (hW : Coherent W)
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y)
    (hDom : ∀ ⦃p x⦄, W p x → R.assigned x) (x : X) :
    (merge R W hW hSat).assigned x ↔ R.assigned x := by
  constructor
  · rintro (h | ⟨_, hx, _⟩)
    · exact h
    · exact hDom hx
  · exact fun h => Or.inl h

section Priority

variable [LinearOrder I]

def reaches (W : I → X → X → Prop) (i : I) (x : X) : Prop := ∃ p, W i p x

/-- A point belongs to the first family whose wave reaches it. -/
def first (W : I → X → X → Prop) (i : I) (x : X) : Prop :=
  reaches W i x ∧ ∀ j < i, ¬reaches W j x

theorem first_unique {W : I → X → X → Prop} {i j : I} {x : X}
    (hi : first W i x) (hj : first W j x) : i = j :=
  le_antisymm (le_of_not_gt fun hij => hi.2 j hij hj.1)
    (le_of_not_gt fun hji => hj.2 i hji hi.1)

theorem exists_first [Fintype I] {W : I → X → X → Prop} {x : X}
    (hx : ∃ i, reaches W i x) : ∃ i, first W i x := by
  classical
  let T := Finset.univ.filter fun i => reaches W i x
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hMin : T.min' hT ∈ T := Finset.min'_mem T hT
  refine ⟨T.min' hT, by simpa [T] using hMin, ?_⟩
  intro j hj hreach
  exact not_lt_of_ge (Finset.min'_le T j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)) hj

/-- Assign each reached point to the first wave family that reaches it. -/
def priorityRow (W : I → X → X → Prop) (hW : ∀ i, Coherent (W i)) : Row X where
  rel x y := ∃ i, first W i x ∧ first W i y ∧ ∃ p, W i p x ∧ W i p y
  symm := by
    rintro x y ⟨i, hx, hy, p, hpx, hpy⟩
    exact ⟨i, hy, hx, p, hpy, hpx⟩
  trans := by
    rintro x y z ⟨i, hx, hy, p, hpx, hpy⟩ ⟨j, hy', hz, q, hqy, hqz⟩
    have h := first_unique hy hy'
    subst j
    exact ⟨i, hx, hz, p, hpx, (hW i hpy hqy z).mpr hqz⟩

theorem priority_assigned_iff [Fintype I] (W : I → X → X → Prop)
    (hW : ∀ i, Coherent (W i)) (x : X) :
    (priorityRow W hW).assigned x ↔ ∃ i, reaches W i x := by
  constructor
  · rintro ⟨i, hx, _, _, _, _⟩
    exact ⟨i, hx.1⟩
  · intro h
    obtain ⟨i, hi⟩ := exists_first h
    obtain ⟨p, hp⟩ := hi.1
    exact ⟨i, hi, hi, p, hp, hp⟩

/-- One wave contains exactly one endpoint of a pair. -/
def boundary (W : X → X → Prop) (x y : X) : Prop :=
  ∃ p, (W p x ∧ ¬W p y) ∨ (W p y ∧ ¬W p x)

theorem boundary_not_related {R : Row X} {W : X → X → Prop} {x y : X}
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y)
    (h : boundary W x y) : ¬R.rel x y := by
  rintro hxy
  obtain ⟨p, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩ := h
  · exact hy (hSat hx hxy)
  · exact hx (hSat hy (R.symm hxy))

theorem boundary_of_assigned_split [Fintype I] {W : I → X → X → Prop}
    (hW : ∀ i, Coherent (W i)) {x y : X}
    (hOne : (priorityRow W hW).assigned x ∨ (priorityRow W hW).assigned y)
    (hSplit : ¬(priorityRow W hW).rel x y) : ∃ i, boundary (W i) x y := by
  classical
  by_cases hx : (priorityRow W hW).assigned x
  · obtain ⟨i, hix⟩ := exists_first ((priority_assigned_iff W hW x).mp hx)
    obtain ⟨p, hpx⟩ := hix.1
    by_cases hy : (priorityRow W hW).assigned y
    · obtain ⟨j, hjy⟩ := exists_first ((priority_assigned_iff W hW y).mp hy)
      obtain ⟨q, hqy⟩ := hjy.1
      rcases lt_trichotomy i j with hij | hij | hji
      · exact ⟨i, p, Or.inl ⟨hpx, fun hy => hjy.2 i hij ⟨p, hy⟩⟩⟩
      · subst j
        exact ⟨i, p, Or.inl ⟨hpx, fun hp => hSplit ⟨i, hix, hjy, p, hpx, hp⟩⟩⟩
      · exact ⟨j, q, Or.inr ⟨hqy, fun hx => hix.2 j hji ⟨q, hx⟩⟩⟩
    · exact ⟨i, p, Or.inl ⟨hpx, fun hp =>
        hy ((priority_assigned_iff W hW y).mpr ⟨i, p, hp⟩)⟩⟩
  · obtain ⟨i, hiy⟩ := exists_first
      ((priority_assigned_iff W hW y).mp (hOne.resolve_left hx))
    obtain ⟨p, hpy⟩ := hiy.1
    exact ⟨i, p, Or.inr ⟨hpy, fun hp =>
      hx ((priority_assigned_iff W hW x).mpr ⟨i, p, hp⟩)⟩⟩

/-- Once both endpoints lie in the same wave, no wave in that family can
contain exactly one of them. -/
theorem not_boundary_of_together {W : X → X → Prop} (hW : Coherent W)
    {p x y : X} (hx : W p x) (hy : W p y) : ¬boundary W x y := by
  rintro ⟨q, (⟨hx', hy'⟩ | ⟨hy', hx'⟩)⟩
  · exact hy' ((hW hx hx' y).mp hy)
  · exact hx' ((hW hy hy' x).mp hx)

end Priority
end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveCharges -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

/-- The number of indices having a specified property. -/
noncomputable def countTrue {I : Type*} [Fintype I] (P : I → Prop) : ℕ := by
  classical exact (Finset.univ.filter P).card

theorem countTrue_fin_succ {n : ℕ} (P : Fin (n + 1) → Prop) : by
    classical exact countTrue P = (if P 0 then 1 else 0) + countTrue (P ∘ Fin.succ) := by
  classical
  simp only [countTrue, Finset.card_filter, Fin.sum_univ_succ, Function.comp_def]

theorem countTrue_le_of_pick {I J : Type*} [Fintype I] [Fintype J]
    {P : I → Prop} {Q : J → Prop} {W : I → J → Prop}
    (hpick : ∀ i, P i → ∃ j, Q j ∧ W i j)
    (hsep : ∀ i i' j, W i j → W i' j → i = i') : countTrue P ≤ countTrue Q := by
  classical
  let f (i : {i : I // P i}) : {j : J // Q j} :=
    ⟨Classical.choose (hpick i.val i.property),
      (Classical.choose_spec (hpick i.val i.property)).1⟩
  have hf : Function.Injective f := by
    intro i i' h
    apply Subtype.ext
    have hi : W i.val (f i).val := (Classical.choose_spec (hpick i.val i.property)).2
    have hi' : W i'.val (f i').val := (Classical.choose_spec (hpick i'.val i'.property)).2
    rw [← h] at hi'
    exact hsep _ _ _ hi hi'
  simpa only [countTrue, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

/-- The data of one trial, after selecting its first families. The relation
`seed j p z` says that `z` is eligible and is in the cell of `p` in family `j`. -/
structure Trial {X : Type*} (B : X → X → Prop) (c q : ℕ) where
  carrier : Fin c → Row X
  seed : Fin c → X → X → Prop
  coherent : ∀ j i, i ≤ q → Coherent (wave B (carrier j) (seed j) i)
  neighbor_assigned : ∀ j i, i < q → ∀ ⦃p x y⦄,
    wave B (carrier j) (seed j) i p x → B x y → (carrier j).assigned y

namespace Trial

variable {c q : ℕ} {B : X → X → Prop}

def W (T : Trial B c q) (j : Fin c) (i : ℕ) := wave B (T.carrier j) (T.seed j) i

def output (T : Trial B c q) (i : Fin q) : Row X :=
  priorityRow (fun j => T.W j i.val) (fun j => T.coherent j _ i.isLt.le)

def merged (T : Trial B c q) (j : Fin c) : Row X :=
  merge (T.carrier j) (T.W j q) (T.coherent j _ le_rfl)
    (fun ⦃_ _ _⦄ => wave_saturated B _ _)

theorem le_merged (T : Trial B c q) (j : Fin c) :
    (T.carrier j).rel ≤ (T.merged j).rel :=
  le_merge _ _ _ _

theorem merged_assigned (T : Trial B c q) (j : Fin c) (x : X) :
    (T.merged j).assigned x ↔ (T.carrier j).assigned x :=
  assigned_merge _ _ _ _ (fun ⦃_ _⦄ => wave_assigned B _ _) _

theorem covered_eventually (T : Trial B c q) (hB : ∀ x, B x x)
    {x : X} (hx : ∃ j p, T.W j 0 p x) (i : Fin q) :
    (T.output i).assigned x := by
  apply (priority_assigned_iff _ _ _).mpr
  obtain ⟨j, p, hp⟩ := hx
  exact ⟨j, p, wave_mono B _ _ hB (Nat.zero_le _) _ _ hp⟩

theorem assigned_pair_of_boundary (T : Trial B c q) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i : Fin q)
    (h : boundary (T.W j i.val) x y) :
    (T.carrier j).assigned x ∧ (T.carrier j).assigned y := by
  obtain ⟨p, (⟨hx, _⟩ | ⟨hy, _⟩)⟩ := h
  · exact ⟨wave_assigned _ _ _ hx, T.neighbor_assigned j _ i.isLt hx hBxy⟩
  · exact ⟨T.neighbor_assigned j _ i.isLt hy (hSym hBxy), wave_assigned _ _ _ hy⟩

theorem not_related_of_boundary (T : Trial B c q) {x y : X}
    (j : Fin c) (i : Fin q) (h : boundary (T.W j i.val) x y) :
    ¬(T.carrier j).rel x y := by
  exact boundary_not_related (R := T.carrier j) (W := T.W j i.val)
    (by intro p v w hv hvw; exact wave_saturated B _ _ hv hvw) h

theorem together_after_boundary (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i : Fin q) {d : ℕ}
    (hid : i.val < d) (h : boundary (T.W j i.val) x y) :
    ∃ p, T.W j d p x ∧ T.W j d p y := by
  obtain ⟨hA, hA'⟩ := T.assigned_pair_of_boundary hSym hBxy j i h
  have hle : i.val ≤ d := Nat.le_of_lt hid
  obtain ⟨p, (⟨hx, _⟩ | ⟨hy, _⟩)⟩ := h
  · exact ⟨p, wave_mono B _ _ hB hle _ _ hx,
      wave_mono B _ _ hB hid _ _ (wave_step B _ _ hx hBxy hA')⟩
  · exact ⟨p, wave_mono B _ _ hB hid _ _ (wave_step B _ _ hy (hSym hBxy) hA),
      wave_mono B _ _ hB hle _ _ hy⟩

theorem merged_pair_of_boundary (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i : Fin q)
    (h : boundary (T.W j i.val) x y) : (T.merged j).rel x y :=
  Or.inr (T.together_after_boundary hB hSym hBxy j i i.isLt h)

theorem boundary_unique (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i i' : Fin q)
    (h : boundary (T.W j i.val) x y) (h' : boundary (T.W j i'.val) x y) : i = i' := by
  rcases lt_trichotomy i.val i'.val with hh | hh | hh
  · obtain ⟨p, hx, hy⟩ := T.together_after_boundary hB hSym hBxy j i hh h
    exact (not_boundary_of_together (T.coherent j _ i'.isLt.le) hx hy h').elim
  · exact Fin.ext hh
  · obtain ⟨p, hx, hy⟩ := T.together_after_boundary hB hSym hBxy j i' hh h'
    exact (not_boundary_of_together (T.coherent j _ i.isLt.le) hx hy h).elim

/-- Count separations at all depths of a single trial. In the auxiliary
construction all points are totalized by singletons, and a covered pair
has the same separation status before and after that totalization. -/
theorem count_separated_outputs (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y)
    (hx : ∃ j p, T.W j 0 p x) :
    countTrue (fun i => ¬(T.output i).rel x y) ≤
      countTrue (fun j => ¬(T.carrier j).rel x y) := by
  apply countTrue_le_of_pick (W := fun i j => boundary (T.W j i.val) x y)
  · intro i hi
    obtain ⟨j, hj⟩ := boundary_of_assigned_split
      (fun j => T.coherent j _ i.isLt.le) (Or.inl (T.covered_eventually hB hx i)) hi
    exact ⟨j, T.not_related_of_boundary j i hj, hj⟩
  · exact fun i i' j => T.boundary_unique hB hSym hBxy j i i'

end Trial

/-- The successive trials at one fixed level. The input rows may gain
new, disjoint classes between trials, and the carriers may keep merging. -/
structure TrialHistory {X : Type*} (B : X → X → Prop) (c q : ℕ) where
  trial : ℕ → Trial B c q
  input : ℕ → Fin c → Row X
  input_frozen : ∀ t j, (input t j).Frozen (input (t + 1) j)
  carrier_domain : ∀ t j x, ((trial t).carrier j).assigned x ↔ (input t j).assigned x
  carrier_contains : ∀ t j, (input t j).rel ≤ ((trial t).carrier j).rel
  merges_persist : ∀ t j, ((trial t).merged j).rel ≤ ((trial (t + 1)).carrier j).rel

namespace TrialHistory

variable {c q : ℕ} {B : X → X → Prop} (H : TrialHistory B c q)

def rows (hist : TrialHistory B c q) (i : Fin q) : ℕ → Row X
  | 0 => Row.empty
  | t + 1 => (rows hist i t).append ((hist.trial t).output i)

def out (i : Fin q) (x y : X) : Prop := ∃ t : ℕ, (H.rows i t).rel x y

def inRel (j : Fin c) (x y : X) : Prop := ∃ t : ℕ, (H.input t j).rel x y

theorem input_frozen_le {s t : ℕ} (h : s ≤ t) (j : Fin c) :
    (H.input s j).Frozen (H.input t j) := by
  induction h with
  | refl => exact Row.Frozen.refl _
  | @step t _ ih => exact ih.trans (H.input_frozen t j)

theorem carrier_mono {s t : ℕ} (h : s ≤ t) (j : Fin c) :
    ((H.trial s).carrier j).rel ≤ ((H.trial t).carrier j).rel := by
  induction h with
  | refl => exact le_rfl
  | @step t _ ih => exact ih.trans (((H.trial t).le_merged j).trans (H.merges_persist t j))

theorem rows_frozen_le {s t : ℕ} (h : s ≤ t) (i : Fin q) :
    (H.rows i s).Frozen (H.rows i t) := by
  induction h with
  | refl => exact Row.Frozen.refl _
  | step _ ih => exact ih.trans (Row.frozen_append _ _)

theorem trial_boundary_of_out_split {x y : X} (i : Fin q)
    (hAssigned : H.out i x x ∨ H.out i y y) (hSplit : ¬H.out i x y) :
    ∃ t j, boundary ((H.trial t).W j i.val) x y := by
  classical
  have h : ∃ n : ℕ, (H.rows i n).assigned x ∨ (H.rows i n).assigned y := by
    rcases hAssigned with ⟨n, hx⟩ | ⟨n, hy⟩
    · exact ⟨n, Or.inl hx⟩
    · exact ⟨n, Or.inr hy⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find h) (by
    intro he
    have hs := Nat.find_spec h
    rw [he] at hs
    exact hs.elim id id)
  have hFirst := Nat.find_spec h
  rw [ht] at hFirst
  have hPrev := Nat.find_min h (show t < Nat.find h by omega)
  have hnX : ¬(H.rows i t).assigned x := fun hx => hPrev (Or.inl hx)
  have hnY : ¬(H.rows i t).assigned y := fun hy => hPrev (Or.inr hy)
  have hNew : ((H.trial t).output i).assigned x ∨ ((H.trial t).output i).assigned y := by
    rcases hFirst with hx | hy
    · exact Or.inl (((H.rows i t).assigned_append ((H.trial t).output i) x).mp hx
        |>.resolve_left hnX)
    · exact Or.inr (((H.rows i t).assigned_append ((H.trial t).output i) y).mp hy
        |>.resolve_left hnY)
  have hNewSplit : ¬((H.trial t).output i).rel x y := fun hxy =>
    hSplit ⟨t + 1, Or.inr ⟨hnX, hnY, hxy⟩⟩
  obtain ⟨j, hj⟩ := boundary_of_assigned_split (fun j => (H.trial t).coherent j _
    i.isLt.le) hNew hNewSplit
  exact ⟨t, j, hj⟩

theorem inRel_split_of_boundary (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (t : ℕ) (j : Fin c) (i : Fin q)
    (h : boundary ((H.trial t).W j i.val) x y) : ¬H.inRel j x y := by
  intro hx
  obtain ⟨s, hs⟩ := hx
  have hAssigned := ((H.carrier_domain t j x).mp
    ((H.trial t).assigned_pair_of_boundary hSym hBxy j i h).1)
  have hRel : (H.input t j).rel x y := by
    rcases le_total s t with hst | hts
    · exact (H.input_frozen_le hst j).1 x y hs
    · exact (H.input_frozen_le hts j).2 hAssigned hs
  exact (H.trial t).not_related_of_boundary j i h (H.carrier_contains t j x y hRel)

theorem boundary_time_unique (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (s t : ℕ) (j : Fin c) (i i' : Fin q)
    (h : boundary ((H.trial s).W j i.val) x y)
    (h' : boundary ((H.trial t).W j i'.val) x y) : i = i' := by
  rcases lt_trichotomy s t with hst | hst | hst
  · have hm := (H.trial s).merged_pair_of_boundary hB hSym hBxy j i h
    have hp := H.merges_persist s j x y hm
    exact ((H.trial t).not_related_of_boundary j i' h'
      (H.carrier_mono hst j x y hp)).elim
  · subst t
    exact (H.trial s).boundary_unique hB hSym hBxy j i i' h h'
  · have hm := (H.trial t).merged_pair_of_boundary hB hSym hBxy j i' h'
    have hp := H.merges_persist t j x y hm
    exact ((H.trial s).not_related_of_boundary j i h
      (H.carrier_mono hst j x y hp)).elim

/-- The charging inequality for permanently assigned output rows. -/
theorem count_separated (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y)
    (hAssigned : ∀ i, H.out i x x ∨ H.out i y y) :
    countTrue (fun i => ¬H.out i x y) ≤ countTrue (fun j => ¬H.inRel j x y) := by
  apply countTrue_le_of_pick (W := fun i j => ∃ t,
    boundary ((H.trial t).W j i.val) x y)
  · intro i hi
    obtain ⟨t, j, h⟩ := H.trial_boundary_of_out_split i (hAssigned i) hi
    exact ⟨j, H.inRel_split_of_boundary hSym hBxy t j i h, t, h⟩
  · rintro i i' j ⟨s, hs⟩ ⟨t, ht⟩
    exact H.boundary_time_unique hB hSym hBxy s t j i i' hs ht

end TrialHistory
end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveGeometry -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

theorem pow_append {R : X → X → Prop} {i j : ℕ} {x y z : X}
    (hxy : RelPow R i x y) (hyz : RelPow R j y z) : RelPow R (i + j) x z := by
  induction j generalizing z with
  | zero =>
    change y = z at hyz
    subst z
    simpa using hxy
  | succ j ih =>
    obtain ⟨t, ht, htz⟩ := hyz
    exact ⟨t, ih ht, htz⟩

theorem pow_refl {R : X → X → Prop} (hR : ∀ x, R x x) (n : ℕ) (x : X) :
    RelPow R n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨x, ih, hR x⟩

theorem pow_mono {R : X → X → Prop} (hR : ∀ x, R x x) {i j : ℕ} (h : i ≤ j) :
    RelPow R i ≤ RelPow R j := by
  intro x y hxy
  induction h with
  | refl => exact hxy
  | @step j _ ih => exact ⟨y, ih, hR y⟩

theorem pow_map {R S : X → X → Prop} (h : R ≤ S) (n : ℕ) :
    RelPow R n ≤ RelPow S n := by
  intro x y hxy
  induction n generalizing y with
  | zero => exact hxy
  | succ n ih =>
    obtain ⟨z, h₁, h₂⟩ := hxy
    exact ⟨z, ih _ h₁, h _ _ h₂⟩

theorem pow_one {R : X → X → Prop} {x y : X} (h : R x y) : RelPow R 1 x y :=
  ⟨x, rfl, h⟩

theorem pow_reverse {R : X → X → Prop} (hR : ∀ ⦃x y⦄, R x y → R y x)
    {n : ℕ} {x y : X} (hxy : RelPow R n x y) : RelPow R n y x := by
  induction n generalizing y with
  | zero => exact Eq.symm hxy
  | succ n ih =>
    obtain ⟨z, h₁, h₂⟩ := hxy
    simpa only [Nat.one_add] using pow_append (pow_one (hR h₂)) (ih h₁)

/-- The moves available during one trial. -/
def hop (B : X → X → Prop) {c : ℕ} (R : Fin c → Row X) (x y : X) : Prop :=
  B x y ∨ ∃ j, (R j).rel x y

theorem hop_refl {B : X → X → Prop} (hB : ∀ x, B x x) {c : ℕ} (R : Fin c → Row X) :
    ∀ x, hop B R x x := fun x => Or.inl (hB x)

theorem hop_symm {B : X → X → Prop} (hB : ∀ ⦃x y⦄, B x y → B y x)
    {c : ℕ} (R : Fin c → Row X) : ∀ ⦃x y⦄, hop B R x y → hop B R y x := by
  intro x y h
  rcases h with h | ⟨j, h⟩
  · exact Or.inl (hB h)
  · exact Or.inr ⟨j, (R j).symm h⟩

theorem wave_trace (B : X → X → Prop) {c : ℕ} (R : Fin c → Row X)
    (S : Fin c → X → X → Prop) (j : Fin c) (i : ℕ) {p x : X}
    (h : wave B (R j) (S j) i p x) :
    ∃ z, S j p z ∧ RelPow (hop B R) (2 * i + 1) z x := by
  induction i generalizing x with
  | zero =>
    obtain ⟨z, hz, hr⟩ := h
    exact ⟨z, hz, pow_one (Or.inr ⟨j, hr⟩)⟩
  | succ i ih =>
    obtain ⟨z, t, hz, hb, hr⟩ := h
    obtain ⟨v, hv, hvz⟩ := ih hz
    refine ⟨v, hv, ?_⟩
    have h' : RelPow (hop B R) ((2 * i + 1) + 1 + 1) v x :=
      ⟨t, ⟨z, hvz, Or.inl hb⟩, Or.inr ⟨j, hr⟩⟩
    rwa [show (2 * i + 1) + 1 + 1 = 2 * (i + 1) + 1 by omega] at h'

section Cells

variable {G : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

def rowOfCell (F : CellFamily G X) : Row X := ⟨F.rel, F.symm, F.trans⟩

theorem rowOfCell_assigned (F : CellFamily G X) (x : X) :
    (rowOfCell F).assigned x ↔ x ∈ F.support :=
  ⟨fun h => (F.endpoints_mem h).1, fun h => F.refl h⟩

def finSeed {c : ℕ} (F : Fin c → CellFamily G X) (Z : Set X) (j : Fin c) (p z : X) : Prop :=
  (F j).rel p z ∧ z ∈ Z

/-- Separation in the trial test makes each family of waves coherent. -/
theorem coherent_of_cellSeparation
    {B : X → X → Prop} (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {c : ℕ} (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    (r : ℕ) (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (j : Fin c) (i : ℕ) (hi : 2 * i + 1 ≤ r) :
    Coherent (wave B (R j) (finSeed F Z j) i) := by
  intro p q x hp hq y
  obtain ⟨u, ⟨hpu, _⟩, hux⟩ := wave_trace B R (finSeed F Z) j i hp
  obtain ⟨v, ⟨hqv, _⟩, hvx⟩ := wave_trace B R (finSeed F Z) j i hq
  have huv : (F j).rel u v := hSep j ((F j).endpoints_mem hpu).2
    ((F j).endpoints_mem hqv).2
    (pow_mono (hop_refl hB R) (by omega)
      u v (pow_append hux (pow_reverse (hop_symm hSym R) hvx)))
  have hpq : (F j).rel p q := (F j).trans hpu ((F j).trans huv ((F j).symm hqv))
  refine wave_seed_congr B (R j) (finSeed F Z j) ?_ i y
  intro z
  exact ⟨fun h => ⟨(F j).trans ((F j).symm hpq) h.1, h.2⟩,
    fun h => ⟨(F j).trans hpq h.1, h.2⟩⟩

/-- Realize a trial from its first cell families and an eligible set. The
eligibility radius is large enough to insert the next carrier saturation. -/
def trialOfCells {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x) :
    Trial B c q where
  carrier := R
  seed := finSeed F Z
  coherent := fun j i hi =>
    coherent_of_cellSeparation hB hSym R F Z r hSep j i (by omega)
  neighbor_assigned := by
    intro j i hi p x y hx hxy
    obtain ⟨z, hz, hzx⟩ := wave_trace B R (finSeed F Z) j i hx
    have hzY : RelPow (hop B R) ((2 * i + 1) + 1) z y := ⟨x, hzx, Or.inl hxy⟩
    exact hZ z hz.2 y (pow_mono (hop_refl hB R) (by omega) _ _ hzY) j

theorem seed_covered {B : X → X → Prop} {c : ℕ} (R : Fin c → Row X)
    (F : Fin c → CellFamily G X) (Z : Set X) {j : Fin c} {x : X}
    (hZ : x ∈ Z) (hF : x ∈ (F j).support) (hR : (R j).assigned x) :
    wave B (R j) (finSeed F Z j) 0 x x :=
  ⟨x, ⟨(F j).refl hF, hZ⟩, hR⟩

/-- A pair in one wave column admits a move path into the old cell and
back out. This records the actual labels available to the new row. -/
theorem wave_pair_path {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {c : ℕ} (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    {j : Fin c} {i r : ℕ} (hri : 2 * i + 1 ≤ r) {p x y : X}
    (hx : wave B (R j) (finSeed F Z j) i p x)
    (hy : wave B (R j) (finSeed F Z j) i p y) :
    RelComp (RelPow (hop B R) r) (RelComp (F j).rel (RelPow (hop B R) r)) x y := by
  obtain ⟨u, hpu, hux⟩ := wave_trace B R (finSeed F Z) j i hx
  obtain ⟨v, hpv, hvy⟩ := wave_trace B R (finSeed F Z) j i hy
  exact ⟨u, pow_mono (hop_refl hB R) hri _ _ (pow_reverse (hop_symm hSym R) hux),
    v, (F j).trans ((F j).symm hpu.1) hpv.1, pow_mono (hop_refl hB R) hri _ _ hvy⟩

end Cells
end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveBorel -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

theorem rowAssigned_borel {R : Row X} (hR : BorelRel R.rel) :
    MeasurableSet {x | R.assigned x} :=
  hR.preimage (measurable_id.prodMk measurable_id)

theorem append_borel {R S : Row X} (hR : BorelRel R.rel) (hS : BorelRel S.rel) :
    BorelRel (R.append S).rel :=
  hR.or (hS.restrict (rowAssigned_borel hR).compl)

theorem boundedLabels_append (L : ProperIntegerLength G) (h : X → ℕ)
    {C D : Set G} {R S : Row X}
    (hR : HasBoundedLabels L h C R.rel) (hS : HasBoundedLabels L h D S.rel) :
    HasBoundedLabels L h (C ∪ D) (R.append S).rel :=
  (hR.union hS).mono_rel (by
    rintro x y (h | ⟨_, _, h⟩)
    · exact Or.inl h
    · exact Or.inr h)

/-- Package a row whose possible displacements are bounded at each point. -/
def cellOfRow (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (R : Row X) (hR : BorelRel R.rel) (hC : HasBoundedLabels L h C R.rel) : CellFamily G X where
  support := {x | R.assigned x}
  rel := R.rel
  measurable_support := rowAssigned_borel hR
  measurable_rel := hR
  endpoints_mem := by intro x y hxy; exact ⟨R.left_assigned hxy, R.right_assigned hxy⟩
  refl := by intro x h; exact h
  symm := R.symm
  trans := R.trans
  finite_class := hC.finite_class
  within_orbit := by
    intro x y hxy
    exact (orbitRel_iff_move x y).mp (hC.withinOrbit x y hxy)

theorem rowOfCell_cellOfRow (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (R : Row X) (hR : BorelRel R.rel) (hC : HasBoundedLabels L h C R.rel) :
    rowOfCell (cellOfRow L h C R hR hC) = R := by cases R; rfl

theorem hop_borel {c : ℕ} {R : Fin c → Row X} {B : X → X → Prop}
    (hB : BorelRel B) (hR : ∀ j, BorelRel (R j).rel) : BorelRel (hop B R) :=
  hB.or (BorelRel.iUnion hR)

omit [MeasurableSpace X] in
theorem hop_orbit {c : ℕ} {R : Fin c → Row X} {B : X → X → Prop}
    (hB : B ≤ (MulAction.orbitRel G X).r)
    (hR : ∀ j, (R j).rel ≤ (MulAction.orbitRel G X).r) :
    hop B R ≤ (MulAction.orbitRel G X).r := by
  rintro x y (h | ⟨i, h⟩)
  · exact hB x y h
  · exact hR i x y h

omit [MeasurableSpace X] in
theorem hop_labels (L : ProperIntegerLength G) (h : X → ℕ)
    {C : Set G} {B : X → X → Prop} {c : ℕ} {R : Fin c → Row X}
    (hB : HasBoundedLabels L h C B) (hR : ∀ i, HasBoundedLabels L h C (R i).rel) :
    HasBoundedLabels L h C (hop B R) := by
  classical
  have hh := HasBoundedLabels.iUnion_finset (L := L) (h := h)
    (Finset.univ : Finset (Fin c)) (fun _ => C) (fun i => (R i).rel) (fun i _ => hR i)
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin c)), (fun _ : Fin c => C) i) ⊆ C := by
    simp only [Finset.mem_univ, iUnion_true]
    exact iUnion_subset fun _ => Subset.rfl
  have h' : HasBoundedLabels L h C (fun x y => ∃ i, (R i).rel x y) :=
    (hh.mono_labels hsub).mono_rel fun x y ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, hi⟩
  exact (hB.union h').mono_labels (union_subset Subset.rfl Subset.rfl)

section Borel

variable [Countable G] [MeasurableConstSMul G X]

theorem wave_borel {B : X → X → Prop} (R : Row X) (S : X → X → Prop)
    (hB : BorelRel B) (hR : BorelRel R.rel) (hS : BorelRel S)
    (hBo : B ≤ (MulAction.orbitRel G X).r)
    (hRo : R.rel ≤ (MulAction.orbitRel G X).r)
    (hSo : S ≤ (MulAction.orbitRel G X).r) (i : ℕ) :
    BorelRel (wave B R S i) ∧ wave B R S i ≤ (MulAction.orbitRel G X).r := by
  induction i with
  | zero => exact ⟨hS.comp hR hSo, RelComp.withinOrbit hSo hRo⟩
  | succ i ih =>
    have he : wave B R S (i + 1) = RelComp (RelComp (wave B R S i) B) R.rel := by
      ext p x
      simp only [wave, RelComp]
      constructor
      · rintro ⟨z,y,hz,hy,hx⟩
        exact ⟨y,⟨z,hz,hy⟩,hx⟩
      · rintro ⟨y,⟨z,hz,hy⟩,hx⟩
        exact ⟨z,y,hz,hy,hx⟩
    rw [he]
    exact ⟨(ih.1.comp hB ih.2).comp hR (RelComp.withinOrbit ih.2 hBo),
      RelComp.withinOrbit (RelComp.withinOrbit ih.2 hBo) hRo⟩

omit [Countable G] [MeasurableConstSMul G X] in
theorem finSeed_borel {c : ℕ} (F : Fin c → CellFamily G X) {Z : Set X}
    (hZ : MeasurableSet Z) (j : Fin c) : BorelRel (finSeed F Z j) :=
  (F j).measurable_rel.inter (hZ.preimage measurable_snd)

theorem waveCell_borel {c : ℕ} {B : X → X → Prop} (R : Fin c → Row X)
    (F : Fin c → CellFamily G X) {Z : Set X}
    (hZ : MeasurableSet Z) (hB : BorelRel B)
    (hBo : B ≤ (MulAction.orbitRel G X).r)
    (hR : ∀ j, BorelRel (R j).rel) (hRo : ∀ j, (R j).rel ≤ (MulAction.orbitRel G X).r)
    (j : Fin c) (i : ℕ) :
    BorelRel (wave B (R j) (finSeed F Z j) i) ∧
    wave B (R j) (finSeed F Z j) i ≤ (MulAction.orbitRel G X).r :=
  wave_borel (R j) _ hB (hR j) (finSeed_borel F hZ j) hBo (hRo j)
    (fun p x h => (F j).withinOrbit p x h.1) i

theorem reaches_borel {I : Type*} {W : I → X → X → Prop}
    (hW : ∀ i, BorelRel (W i)) (hO : ∀ i, W i ≤ (MulAction.orbitRel G X).r) (i : I) :
    MeasurableSet {x | reaches W i x} := by
  rw [show {x | reaches W i x} = RelImage (W i) univ by ext x; simp [reaches, RelImage]]
  exact measurableSet_relImage (hW i) (hO i) MeasurableSet.univ

theorem first_borel {I : Type*} [LinearOrder I] [Countable I] {W : I → X → X → Prop}
    (hW : ∀ i, BorelRel (W i)) (hO : ∀ i, W i ≤ (MulAction.orbitRel G X).r) (i : I) :
    MeasurableSet {x | first W i x} := by
  have he : {x | first W i x} =
      {x | reaches W i x} ∩ ⋂ j : {j : I // j < i}, {x | ¬reaches W j x} := by
    ext x
    simp only [first, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  rw [he]
  exact (reaches_borel hW hO i).inter (MeasurableSet.iInter fun j =>
    (reaches_borel hW hO j.val).compl)

theorem waveRow_borel {W : X → X → Prop} (hW : Coherent W) (hMeas : BorelRel W)
    (hO : W ≤ (MulAction.orbitRel G X).r) : BorelRel (waveRow W hW).rel :=
  hMeas.inv.comp hMeas (fun x y h => (MulAction.orbitRel G X).iseqv.symm (hO y x h))

theorem priorityRow_borel {I : Type*} [LinearOrder I] [Countable I]
    {W : I → X → X → Prop} (hW : ∀ i, Coherent (W i))
    (hMeas : ∀ i, BorelRel (W i)) (hO : ∀ i, W i ≤ (MulAction.orbitRel G X).r) :
    BorelRel (priorityRow W hW).rel :=
  BorelRel.iUnion fun i => (waveRow_borel (hW i) (hMeas i) (hO i)).restrict
    (first_borel hMeas hO i)

theorem merge_borel {R : Row X} {W : X → X → Prop}
    (hW : Coherent W) (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y)
    (hR : BorelRel R.rel) (hMeas : BorelRel W) (hO : W ≤ (MulAction.orbitRel G X).r) :
    BorelRel (merge R W hW hSat).rel :=
  hR.or (waveRow_borel hW hMeas hO)

end Borel

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.CoverFirst -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite PaletteWord CoverSlots
open scoped Pointwise

variable {G Γ X : Type*} [Group G] [Countable G] [CommGroup Γ] [Countable Γ]
variable [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

/-- Labels obtained by lifting two chart sites, performing a horizontal move,
and returning to the roots. -/
def chartLabels (V : Finset Γ) (σ : Γ → G) (C : Set G) : Set G :=
  ((σ '' (V : Set Γ))⁻¹ * C) * (σ '' (V : Set Γ))

theorem mem_chartLabels (V : Finset Γ) (σ : Γ → G) {C : Set G} {v w : Γ} {g : G}
    (hv : v ∈ V) (hw : w ∈ V) (hg : g ∈ C) : (σ v)⁻¹*g*σ w ∈ chartLabels V σ C :=
  Set.mul_mem_mul (Set.mul_mem_mul (by simpa only [Set.mem_inv,inv_inv] using mem_image_of_mem σ hv) hg)
    (mem_image_of_mem σ hw)

theorem controlled_chartLabels {A H : Subgroup G} [A.Normal]
    (V : Finset Γ) (σ : Γ → G) (hσ : ∀ v ∈ V, σ v ∈ H) {C : Set G}
    (hC : Controlled A H C) : Controlled A H (chartLabels V σ C) := by
  have hF : Controlled A H (σ '' (V : Set Γ)) := Controlled.of_finite (V.finite_toSet.image σ)
    (by rintro _ ⟨v,hv,rfl⟩; exact hσ v hv)
  exact (hF.inv.mul hC).mul hF

open ChartModel in
/-- A chart rule with a normalized site yields the first cover on the
surviving roots. Slot equivalence suffices once the normalized sites agree
under every move whose endpoints get the same color. -/
theorem exists_firstCells (L : ProperIntegerLength G) (h : X → ℕ)
    (U : Set X) (hU : MeasurableSet U) (V : Finset Γ) (σ : Γ → G)
    (F : Finset G) (π : G → Γ) (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹)
    (D : BorelNear X) (W : Set X) (a b : ℕ) (C : Set G) (β : ℕ)
    (hMaps : MapsTo (associated σ) (domain U V) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → v ∈ V →
      v * (π g)⁻¹ ∈ V → g ∈ F → D.near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : D.boundComp W a b)
    (hLabels : ∀ ⦃x y : X⦄, D.near b x y → ∃ g ∈ C, g • x = y ∧ L.len g ≤ β)
    {K : Finset Γ} {d : ℕ} (r : Rules (fun _ : Layer Γ => 0) K d)
    (hK : (1 : Γ) ∈ K) (hFK : ∀ g ∈ F, π g ∈ K) (hV : r.V ⊆ V)
    {p : Layer Γ → ℕ} (q : X → Raw p) (hq : ∀ j v, Measurable (fun x => q x j v))
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ x ∈ U, ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) (V : Set Γ) (q x j))
    (hDomain : ∀ j, r.readSites p K j ⊆ V)
    (hLink : ∀ ⦃x : X⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → g ∈ F →
      ∀ (j : Layer Γ) (v : Γ), v ∈ V → v * π g ∈ V → q x j (v * π g) = q (g • x) j v) :
    ∃ cells : Fin (d+1) → CellFamily G X,
      (∀ i, (cells i).support ⊆ U ∧ (cells i).Separated (moveRel (F : Set G)) ∧
        HasBoundedLabels L h (chartLabels V σ C) (cells i).rel) ∧
      ∀ x ∈ U, ∃ i, x ∈ (cells i).support := by
  classical
  let N := CoverSlots.near F π hF hπ (X := X)
  let val (x : X) := r.evaluateRaw (q x)
  let site (x : X) : X × Γ := (x,(val x).2)
  have hVal : Measurable val := r.evaluateRaw_measurable hq
  have hSite : Measurable site := measurable_id.prodMk hVal.snd
  have hDom {x : X} (hx : x ∈ U) : site x ∈ domain U V :=
    ⟨hx,hV (r.evaluateRaw_normalizer_mem hK _ (q x) hp (hProper x hx) (fun j _ hv => hDomain j hv))⟩
  let R (i : Fin (d+1)) : Recursive.Row X := {
    rel := fun x y => (val x).1 = i ∧ (val y).1 = i ∧ N.comp 1 (domain U V) (site x) (site y)
    symm := by rintro x y ⟨hx,hy,hxy⟩; exact ⟨hy,hx,N.comp_symm hxy⟩
    trans := by
      rintro x y z ⟨hx,_,hxy⟩ ⟨_,hz,hyz⟩
      exact ⟨hx,hz,N.comp_trans hxy hyz⟩ }
  have hR (i : Fin (d+1)) : BorelRel (R i).rel := by
    have hD₀ : MeasurableSet (domain U V) := hU.prod MeasurableSet.of_discrete
    exact ((measurableSet_singleton i).preimage (hVal.fst.comp measurable_fst)).inter
      (((measurableSet_singleton i).preimage (hVal.fst.comp measurable_snd)).inter
        ((N.measurableSet_comp hD₀ 1).preimage ((hSite.comp measurable_fst).prodMk (hSite.comp measurable_snd))))
  have hRmove {x y : X} (hxy : N.comp 1 (domain U V) (site x) (site y)) :
      ∃ g ∈ chartLabels V σ C, g • x = y ∧ L.len g ≤ 2 * V.sup (L.len ∘ σ) + β := by
    obtain ⟨g,hg,he,hlen⟩ := hLabels (comp_associated hMaps hstep hD hxy)
    have hy : (site y).2 ∈ V := (N.comp_end hxy).2
    have hx : (site x).2 ∈ V := (N.comp_start hxy).2
    refine ⟨(σ (site y).2)⁻¹*g*σ (site x).2,mem_chartLabels V σ hy hx hg,?_,?_⟩
    · simp only [mul_smul]
      change (σ (site y).2)⁻¹ • (g • (associated σ (site x))) = y
      rw [he]
      exact inv_smul_smul _ _
    · have h₁ := L.len_mul ((σ (site y).2)⁻¹) g
      have h₂ := L.len_mul ((σ (site y).2)⁻¹*g) (σ (site x).2)
      have h₃ : L.len (σ (site x).2) ≤ V.sup (L.len ∘ σ) := Finset.le_sup (f := L.len ∘ σ) hx
      have h₄ : L.len (σ (site y).2) ≤ V.sup (L.len ∘ σ) := Finset.le_sup (f := L.len ∘ σ) hy
      rw [L.len_inv] at h₁
      omega
  have hRL (i : Fin (d+1)) : HasBoundedLabels L h (chartLabels V σ C) (R i).rel :=
    ⟨fun _ => 2 * V.sup (L.len ∘ σ) + β, monotone_const,
      fun _ _ hxy => ⟨hRmove hxy.2.2,hRmove (N.comp_symm hxy.2.2)⟩⟩
  let cells (i : Fin (d+1)) := Recursive.cellOfRow L h _ (R i) (hR i) (hRL i)
  refine ⟨cells,fun i => ⟨?_,?_,hRL i⟩,?_⟩
  · intro x hx
    exact (N.comp_start (show (R i).rel x x from hx).2.2).1
  · rintro x y hx hy ⟨g,hg,hxy⟩
    have hx' : (R i).rel x x := hx
    have hy' : (R i).rel y y := hy
    have hxU : x ∈ U := (N.comp_start hx'.2.2).1
    have hyU : y ∈ U := (N.comp_start hy'.2.2).1
    have hEq : (val y).2 * π g = (val x).2 := by
      subst y
      apply r.evaluateRaw_equivariant hK _ (q x) (q (g • x)) hp (hProper x hxU)
        (fun j _ hv => hDomain j hv) (hFK g hg) (hFK g hg) _ (hx'.1.trans hy'.1.symm)
      intro addr ha t ht
      have h₁ : t * addr.2 ∈ V := hDomain addr.1 (Finset.mem_mul.mpr
        ⟨t,ht,addr.2,r.mem_shiftSites.mpr ⟨addr.2,ha,1,hK,mul_one _⟩,rfl⟩)
      have h₂ : t * (addr.2 * π g) ∈ V := hDomain addr.1 (Finset.mem_mul.mpr
        ⟨t,ht,addr.2 * π g,r.mem_shiftSites.mpr ⟨addr.2,ha,π g,hFK g hg,rfl⟩,rfl⟩)
      simpa only [mul_assoc] using hLink hxU hyU hg addr.1 (t*addr.2) h₁ (by simpa only [mul_assoc] using h₂)
    refine ⟨hx'.1,hy'.1,N.comp_single (hDom hxU) (hDom hyU) ((near_one_iff F π).mpr ?_)⟩
    refine Or.inr ⟨g,hg,hxy,?_⟩
    change (val x).2 * (π g)⁻¹ = (val y).2
    rw [← hEq,mul_inv_cancel_right]
  · intro x hx
    exact ⟨(val x).1,rfl,rfl,N.comp_refl (hDom hx)⟩

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverPaletteRun -/
section

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite PaletteWord CoverSlots ChartModel
open scoped Pointwise

variable {G Γ X : Type*} [Group G] [Countable G] [CommGroup Γ] [Countable Γ]
variable [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
variable {A : Subgroup G} [A.Normal]

private theorem flat_MetabelianProof_CoverPaletteRun_bad_after_horizontal {z x : X} (g a : G) (ha : a ∈ A)
    (hax : a • z = x) (hbad : ¬ moveRel (A : Set G) z (g • z)) :
    ¬ moveRel (A : Set G) x (g • x) := by
  rintro ⟨b,hb,hbx⟩
  have han : g*a⁻¹*g⁻¹ ∈ A := (inferInstance : A.Normal).conj_mem _ (A.inv_mem ha) g
  apply hbad
  refine ⟨(g*a⁻¹*g⁻¹)*b*a,A.mul_mem (A.mul_mem han hb) ha,?_⟩
  rw [mul_smul, hax, mul_smul, hbx, ← mul_smul]
  simp [mul_assoc, ← hax, mul_smul]

private def flat_MetabelianProof_CoverPaletteRun_horizontalNear (A : Subgroup G) (L : ProperIntegerLength G) (m : ℕ) : BorelNear X :=
  wordNear (generators A L m) (fun {_} h => generators_inv A L m h)

private theorem flat_MetabelianProof_CoverPaletteRun_label_of_horizontal_near (A : Subgroup G) (L : ProperIntegerLength G)
    (m b : ℕ) {x y : X}
    (hxy : (flat_MetabelianProof_CoverPaletteRun_horizontalNear A L m).near b x y) :
    ∃ g ∈ horizontalSubgroup A L m, g • x = y ∧ L.len g ≤ m*b := by
  obtain ⟨g,hg,he⟩ := wordNear_near_iff.mp hxy
  refine ⟨g,word_mem_subgroup _ (fun _ ht => Subgroup.subset_closure ht) hg,he,?_⟩
  obtain ⟨w,hw,hmem,rfl⟩ := hg
  exact (CoverComparison.len_prod_le L m w fun t ht => ((mem_generators A L m t).mp (hmem t ht)).2).trans
    (Nat.mul_le_mul_left _ hw)

set_option maxHeartbeats 2400000 in
/-- Use the representatives of the surviving slot components as seed
coordinates, then apply the finite chart rule. -/
theorem exists_planned_firstCells (A : Subgroup G) [A.Normal]
    (L : ProperIntegerLength G) (h : X → ℕ)
    (U : Set X) (hU : MeasurableSet U) (σ : Γ → G)
    (F : Finset G) (π : G → Γ) (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹)
    {K : Finset Γ} {d : ℕ} (r : Rules (fun _ : Layer Γ => 0) K d)
    (hK : (1 : Γ) ∈ K) (hFK : ∀ g ∈ F, π g ∈ K)
    (slope : ℕ) (P : HorizontalPlan r A L σ slope X)
    (W : Set X) (a b : ℕ)
    (hMaps : MapsTo (associated σ) (domain U (ball r.chartMoves P.R)) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U →
      v ∈ ball r.chartMoves P.R → v * (π g)⁻¹ ∈ ball r.chartMoves P.R → g ∈ F →
      (flat_MetabelianProof_CoverPaletteRun_horizontalNear A L (slope*(P.R+1))).near a
        (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : (flat_MetabelianProof_CoverPaletteRun_horizontalNear A L (slope*(P.R+1))).boundComp W a b)
    (hSecond : ∀ x ∈ U, ∀ u ∈ r.chartMoves, ∀ v ∈ ball r.chartMoves P.R,
      u*v ∈ ball r.chartMoves P.R →
      (flat_MetabelianProof_CoverPaletteRun_horizontalNear A L (slope*(P.R+1))).near a
        (σ u • (σ v • x)) (σ (u*v) • x))
    (hDistinct : ∀ x ∈ U, ∀ u ∈ r.chartMoves, u ≠ 1 → ∀ v ∈ ball r.chartMoves P.R,
      ¬ moveRel (A : Set G) (σ v • x) (σ u • (σ v • x))) :
    ∃ cells : Fin (d+1) → CellFamily G X,
      (∀ i, (cells i).support ⊆ U ∧ (cells i).Separated (moveRel (F : Set G)) ∧
        HasBoundedLabels L h (chartLabels (ball r.chartMoves P.R) σ
          (horizontalSubgroup A L (slope*(P.R+1)))) (cells i).rel) ∧
      ∀ x ∈ U, ∃ i, x ∈ (cells i).support := by
  classical
  let V := ball r.chartMoves P.R
  let m := slope*(P.R+1)
  let B := generators A L m
  let hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B := fun {_} h => generators_inv A L m h
  let D : BorelNear X := wordNear B hB
  let N := CoverSlots.near F π hF hπ (X := X)
  obtain ⟨rep,hRep,hRepNear,hRepEq⟩ :=
    exists_component_representative (F := F) (π := π) (hF := hF) (hπ := hπ)
      (V := V) (σ := σ) hU hMaps hstep hD
  obtain ⟨c,hc,hSeed⟩ := P.seed (b+a)
  let q (x : X) : Raw (fun _ : Layer Γ => P.p) := fun _ v => c (rep (x,v))
  have hq (j : Layer Γ) (v : Γ) : Measurable (fun x => q x j v) :=
    (hc.comp hRep).comp (measurable_id.prodMk measurable_const)
  have hProper (x : X) (hx : x ∈ U) (j : Layer Γ) (hj : j ∈ r.activeLayers) :
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) (V : Set Γ) (q x j) := by
    apply (layerProperOn_iff _ _ _).mpr
    intro u hu hu1 v hv huv
    have huT := r.layer_subset_chartMoves j hj hu
    have hz (v' : Γ) (hv' : v' ∈ V) : ∃ g, IsWord B b g ∧ g • (σ v' • x) = rep (x,v') :=
      wordNear_near_iff.mp (hRepNear (x,v') ⟨hx,hv'⟩)
    obtain ⟨e,he,heq⟩ := hz v hv
    obtain ⟨f,hf,hfq⟩ := hz (u*v) huv
    obtain ⟨p,hp,hpq⟩ := wordNear_near_iff.mp (hSecond x hx u huT v hv huv)
    have heA : e ∈ A := word_mem_subgroup A (fun t ht => ((mem_generators A L m t).mp ht).1) he
    have hbad : ¬ moveRel (A : Set G) (rep (x,v)) (σ u • rep (x,v)) :=
      flat_MetabelianProof_CoverPaletteRun_bad_after_horizontal (σ u) e heA heq (hDistinct x hx u huT hu1 v hv)
    have he' : e⁻¹ ∈ horizontalWordBall A L m (b+a) :=
      (word_horizontal A L m _ _).mp (word_mono (fun _ h => h) (Nat.le_add_right _ _) (word_inv hB he))
    have hf' : f*p ∈ horizontalWordBall A L m (b+a) :=
      (word_horizontal A L m _ _).mp (word_mul hf hp)
    have hEq : (f*p) • (σ u • (e⁻¹ • rep (x,v))) = rep (x,u*v) := by
      rw [← heq,inv_smul_smul,mul_smul,hpq,hfq]
    change c (rep (x,v)) ≠ c (rep (x,u*v))
    rw [← hEq]
    exact hSeed (rep (x,v)) u huT hbad _ he' _ hf'
  have hLink {x : X} {g : G} (hx : x ∈ U) (hy : g • x ∈ U) (hg : g ∈ F)
      (j : Layer Γ) (v : Γ) (hv : v ∈ V) (hvg : v*π g ∈ V) :
      q x j (v*π g) = q (g • x) j v := by
    apply congrArg c
    apply hRepEq
    apply N.comp_single (show (x,v*π g) ∈ domain U V from ⟨hx,hvg⟩)
      (show (g • x,v) ∈ domain U V from ⟨hy,hv⟩)
    exact (near_one_iff F π).mpr (Or.inr ⟨g,hg,rfl,mul_inv_cancel_right _ _⟩)
  exact exists_firstCells L h U hU V σ F π hF hπ D W a b (horizontalSubgroup A L m) (m*b)
    hMaps hstep hD (fun {_ _} hxy => flat_MetabelianProof_CoverPaletteRun_label_of_horizontal_near A L m b hxy) r hK hFK P.ruleSites
    q hq P.p_layer hProper P.readSites (fun {_ _} hx hy hg j v hv hvg => hLink hx hy hg j v hv hvg)

end MetabelianHyperfinite

end

/- Source: HirschProof.DimensionEquality -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

private theorem flat_HirschProof_DimensionEquality_union_attach {A B : Set X} {r a b : ℕ}
    (hA : D.boundComp A r a) (hB : D.boundComp B (r+a+r) b)
    {x y : X} (hx : x ∈ B) (h : D.comp r (A∪B) x y) :
    D.near (b+r+a) x y := by
  have haux {z : X} (p : Relation.ReflTransGen (D.edge r (A∪B)) x z) :
      D.comp (r+a+r) B x z ∨ ∃ u v, D.comp (r+a+r) B x u ∧
        D.near r u v ∧ D.comp r A v z := by
    induction p with
    | refl => exact Or.inl (D.comp_refl hx)
    | @tail y z p e ih =>
      have hyz := e.2.2
      by_cases hzB : z ∈ B
      · left
        rcases ih with hxy|⟨u,v,hxu,huv,hvy⟩
        · exact D.comp_trans hxy (D.comp_single (D.comp_end hxy) hzB
            (D.mono (by omega) hyz))
        · exact D.comp_trans hxu (D.comp_single (D.comp_end hxu) hzB
            (D.triangle (D.triangle huv (hA hvy)) hyz))
      · right
        have hzA : z ∈ A := e.2.1.resolve_right hzB
        rcases ih with hxy|⟨u,v,hxu,huv,hvy⟩
        · exact ⟨y,z,hxy,hyz,D.comp_refl hzA⟩
        · exact ⟨u,v,hxu,huv,D.comp_trans hvy (D.comp_single (D.comp_end hvy) hzA hyz)⟩
  rcases haux h.2 with hB' | ⟨u,v,hxu,huv,hvy⟩
  · exact D.mono (by omega) (hB hB')
  · exact D.triangle (D.triangle (hB hxu) huv) (hA hvy)

/-- Glue two bounded-component sets, separating the second set at the
larger scale needed to carry bridges through the first. -/
theorem BorelNear.boundComp_union_larger_scale {A B : Set X} {r a b : ℕ}
    (hA : D.boundComp A r a) (hB : D.boundComp B (r+a+r) b) :
    D.boundComp (A∪B) r (2*(b+r+a)) := by
  classical
  intro x y hxy
  by_cases he : ∃ z ∈ B, D.comp r (A∪B) x z
  · obtain ⟨z,hz,hxz⟩ := he
    have hzx := D.comp_symm hxz
    have hx := flat_HirschProof_DimensionEquality_union_attach D hA hB hz hzx
    have hy := flat_HirschProof_DimensionEquality_union_attach D hA hB hz (D.comp_trans hzx hxy)
    exact D.mono (by omega) (D.triangle (D.symm _ hx) hy)
  · have hxA : x ∈ A := hxy.1.resolve_right (fun hxB => he ⟨x,hxB,D.comp_refl hxy.1⟩)
    have hxy' : D.comp r A x y := by
      refine ⟨hxA,?_⟩
      have h0 := hxy.1
      have hp := hxy.2
      clear hxy
      induction hp with
      | refl => exact .refl
      | @tail u v h₁ h₂ ih =>
        have hv : v ∈ A := h₂.2.1.resolve_right (fun hvB => he ⟨v,hvB,h0,h₁.tail h₂⟩)
        exact ih.tail ⟨D.comp_end ⟨hxA,ih⟩,hv,h₂.2.2⟩
    exact D.mono (by omega) (hA hxy')

private def flat_HirschProof_DimensionEquality_HasCover (d r R : ℕ) (A : Set X) : Prop :=
  ∃ U : Fin (d+1) → Set X, (∀ i, U i ⊆ A) ∧ (∀ i, MeasurableSet (U i)) ∧
    (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R

private theorem flat_HirschProof_DimensionEquality_hasCover_empty (d r R : ℕ) : flat_HirschProof_DimensionEquality_HasCover D d r R (∅ : Set X) :=
  ⟨fun _ => ∅,fun _ => Subset.rfl,fun _ => MeasurableSet.empty,fun _ h => h.elim,by
    intro i x y hxy
    exact hxy.1.elim⟩

private theorem flat_HirschProof_DimensionEquality_hasCover_union {d r a b : ℕ} {A B : Set X}
    (hA : flat_HirschProof_DimensionEquality_HasCover D d r a A) (hB : flat_HirschProof_DimensionEquality_HasCover D d (r+a+r) b B) :
    flat_HirschProof_DimensionEquality_HasCover D d r (2*(b+r+a)) (A∪B) := by
  obtain ⟨U,hU,hUm,hUall,hUB⟩ := hA
  obtain ⟨V,hV,hVm,hVall,hVB⟩ := hB
  refine ⟨fun i => U i ∪ V i,fun i => union_subset_union (hU i) (hV i),
    fun i => (hUm i).union (hVm i),?_,fun i => D.boundComp_union_larger_scale (hUB i) (hVB i)⟩
  rintro x (hx|hx)
  · obtain ⟨i,hi⟩ := hUall x hx
    exact ⟨i,Or.inl hi⟩
  · obtain ⟨i,hi⟩ := hVall x hx
    exact ⟨i,Or.inr hi⟩

/-- If the dimension is Borel-finite, an ordinary dimension bound is
also a Borel dimension bound. Theorem 4.2 in the form needed here. -/
theorem BorelNear.asdim_of_ordinary_of_borelFinite [StandardBorelSpace X]
    {d d' : ℕ} {A : Set X} (ho : OrdinaryAsdimLE D d A)
    (hb : BorelAsdimLE D d' A) : BorelAsdimLE D d A := by
  classical
  intro r
  choose U R hU hUa hUb using ho
  let m : ℕ → ℕ := Nat.rec 0 (fun _ a => 2*(R (r+a+r)+r+a))
  let T (n : ℕ) := r+m n+r
  let large := (Finset.range (d'+1)).sup T
  obtain ⟨S,B,hS,hSm,hSa,hSb⟩ := hb large
  let W (n : ℕ) := ⋃ i : Fin (d'+1), ⋃ _ : i.val < n, S i
  have hW0 : W 0 = ∅ := by
    ext x
    simp [W]
  have hWsucc {n : ℕ} (hn : n < d'+1) :
      W (n+1) = W n ∪ S ⟨n,hn⟩ := by
    ext x
    simp only [W,mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,hi,hx⟩
      by_cases h : i.val < n
      · exact Or.inl ⟨i,h,hx⟩
      · have hi' : i = ⟨n,hn⟩ := Fin.ext (by simp; omega)
        exact Or.inr (hi' ▸ hx)
    · rintro (⟨i,hi,hx⟩|hx)
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),hx⟩
      · exact ⟨⟨n,hn⟩,Nat.lt_succ_self n,hx⟩
  have hWA : W (d'+1) = A := by
    ext x
    simp only [W,mem_iUnion]
    constructor
    · rintro ⟨i,_,hx⟩
      exact hS i hx
    · intro hx
      obtain ⟨i,hi⟩ := hSa x hx
      exact ⟨i,i.isLt,hi⟩
  have hc (n : ℕ) (hn : n ≤ d'+1) : flat_HirschProof_DimensionEquality_HasCover D d r (m n) (W n) := by
    induction n with
    | zero =>
      rw [hW0]
      exact flat_HirschProof_DimensionEquality_hasCover_empty D d r _
    | succ n ih =>
      have hlt : n < d'+1 := hn
      let i : Fin (d'+1) := ⟨n,hlt⟩
      have hT : T n ≤ large := Finset.le_sup (f := T) (Finset.mem_range.mpr hlt)
      have hnew : flat_HirschProof_DimensionEquality_HasCover D d (T n) (R (T n)) (S i) :=
        D.borel_cover_on_bounded_components (hS i) (hSm i) (hSb i) hT
          (U (T n)) (hUa (T n)) (hUb (T n))
      rw [hWsucc hlt]
      exact flat_HirschProof_DimensionEquality_hasCover_union D (ih (Nat.le_of_succ_le hn)) hnew
  have ha := hc (d'+1) le_rfl
  rw [hWA] at ha
  obtain ⟨V,hV,hVm,hVa,hVb⟩ := ha
  exact ⟨V,m (d'+1),hV,hVm,hVa,hVb⟩

end LocalHirschHyperfinite

end

/- Source: HirschProof.ProperOrbitMetrics -/
section

set_option autoImplicit false
noncomputable section

namespace LocalHirschHyperfinite

open Set

/-- Closed integer balls for a left-invariant proper length on a countable group. -/
structure ProperGroupBalls (G : Type*) [Group G] where
  ball : ℕ → Finset G
  one_mem : ∀ r, 1 ∈ ball r
  inv_mem : ∀ {r g}, g ∈ ball r → g⁻¹ ∈ ball r
  mul_mem : ∀ {r s g h}, g ∈ ball r → h ∈ ball s → h*g ∈ ball (r+s)
  mono : Monotone ball
  zero : ∀ {g}, g ∈ ball 0 → g = 1
  exhaustive : ∀ g, ∃ r, g ∈ ball r

namespace ProperGroupBalls

variable {G : Type*} [Group G]

theorem finite_subset (B : ProperGroupBalls G) (F : Finset G) :
    ∃ r, ∀ g ∈ F, g ∈ B.ball r := by
  classical
  choose r hr using B.exhaustive
  exact ⟨F.sup r, fun g hg => B.mono (Finset.le_sup hg) (hr g)⟩

/-- The enumerated letter with index `i` and its inverse both cost `i+1`. -/
private def flat_HirschProof_ProperOrbitMetrics_weightedStep (e : ℕ → G) (a : ℕ) (x y : G) : Prop :=
  ∃ i, a = i+1 ∧ (e i*x = y ∨ (e i)⁻¹*x = y)

private theorem flat_HirschProof_ProperOrbitMetrics_weightedStep_symm (e : ℕ → G) :
    ∀ a x y, flat_HirschProof_ProperOrbitMetrics_weightedStep e a x y → flat_HirschProof_ProperOrbitMetrics_weightedStep e a y x := by
  rintro a x y ⟨i,hi,hxy | hxy⟩
  · exact ⟨i,hi,Or.inr (by rw [← hxy, inv_mul_cancel_left])⟩
  · exact ⟨i,hi,Or.inl (by rw [← hxy, mul_inv_cancel_left])⟩

private theorem flat_HirschProof_ProperOrbitMetrics_weightedWalk_right_mul (e : ℕ → G) {x y : G} {a : ℕ}
    (h : CostWalk (flat_HirschProof_ProperOrbitMetrics_weightedStep e) x y a) (z : G) :
    CostWalk (flat_HirschProof_ProperOrbitMetrics_weightedStep e) (x*z) (y*z) a := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    obtain ⟨i,hi,hxy | hxy⟩ := h
    · exact .cons ⟨i,hi,Or.inl (by rw [← mul_assoc, hxy])⟩ ih
    · exact .cons ⟨i,hi,Or.inr (by rw [← mul_assoc, hxy])⟩ ih

private theorem flat_HirschProof_ProperOrbitMetrics_weightedWalk_finiteBound [DecidableEq G] (e : ℕ → G) {r a : ℕ} {x y : G}
    (h : CostWalk (flat_HirschProof_ProperOrbitMetrics_weightedStep e) x y a) (har : a ≤ r) :
    ∃ g ∈ wordBall (((Finset.range r).image e) ∪ ((Finset.range r).image fun i => (e i)⁻¹)) a,
      g*x = y := by
  classical
  let A := ((Finset.range r).image e) ∪ ((Finset.range r).image fun i => (e i)⁻¹)
  change ∃ g ∈ wordBall A a, g*x = y
  induction h with
  | nil => exact ⟨1,one_mem_wordBall A 0,one_mul _⟩
  | @cons x y z a b hs _ ih =>
    obtain ⟨k,hk,hkz⟩ := ih (by omega)
    obtain ⟨i,hi,his | his⟩ := hs
    · have hm : e i ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      exact ⟨k*e i,wordBall_mono A (by omega) (wordBall_append_mem A hk hm),
        by rw [mul_assoc,his,hkz]⟩
    · have hm : (e i)⁻¹ ∈ A := Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun j => (e j)⁻¹) (Finset.mem_range.mpr (by omega)))
      exact ⟨k*(e i)⁻¹,wordBall_mono A (by omega) (wordBall_append_mem A hk hm),
        by rw [mul_assoc,his,hkz]⟩

private def flat_HirschProof_ProperOrbitMetrics_WeightedBall (e : ℕ → G) (r : ℕ) : Set G :=
  {g | ∃ a ≤ r, CostWalk (flat_HirschProof_ProperOrbitMetrics_weightedStep e) 1 g a}

private theorem flat_HirschProof_ProperOrbitMetrics_finite_weightedBall (e : ℕ → G) (r : ℕ) : (flat_HirschProof_ProperOrbitMetrics_WeightedBall e r).Finite := by
  classical
  let A := ((Finset.range r).image e) ∪ ((Finset.range r).image fun i => (e i)⁻¹)
  apply (wordBall A r).finite_toSet.subset
  rintro g ⟨a,ha,h⟩
  obtain ⟨k,hk,he⟩ := flat_HirschProof_ProperOrbitMetrics_weightedWalk_finiteBound e h ha
  have hkg : k = g := by simpa only [mul_one] using he
  subst k
  exact wordBall_mono A ha hk

/-- A chosen enumeration yields integer balls containing every group element at a finite radius. -/
def ofEnumeration (e : ℕ → G) (he : Function.Surjective e) : ProperGroupBalls G := by
  let B (n : ℕ) := (flat_HirschProof_ProperOrbitMetrics_finite_weightedBall e n).toFinset
  have hB (n : ℕ) (g : G) : g ∈ B n ↔ ∃ a ≤ n, CostWalk (flat_HirschProof_ProperOrbitMetrics_weightedStep e) 1 g a :=
    Set.Finite.mem_toFinset _
  refine {
    ball := B
    one_mem := fun r => (hB r 1).mpr ⟨0,Nat.zero_le r,.nil _⟩
    inv_mem := ?_
    mul_mem := ?_
    mono := ?_
    zero := ?_
    exhaustive := ?_ }
  · intro r g hg
    obtain ⟨a,ha,p⟩ := (hB r g).mp hg
    refine (hB r g⁻¹).mpr ⟨a,ha,?_⟩
    simpa only [mul_inv_cancel,one_mul] using flat_HirschProof_ProperOrbitMetrics_weightedWalk_right_mul e (p.reverse (flat_HirschProof_ProperOrbitMetrics_weightedStep_symm e)) g⁻¹
  · intro r s g h hg hh
    obtain ⟨a,ha,p⟩ := (hB r g).mp hg
    obtain ⟨b,hb,q⟩ := (hB s h).mp hh
    refine (hB _ _).mpr ⟨a+b,Nat.add_le_add ha hb,p.append ?_⟩
    simpa only [one_mul] using flat_HirschProof_ProperOrbitMetrics_weightedWalk_right_mul e q g
  · intro r s hrs g hg
    obtain ⟨a,ha,h⟩ := (hB r g).mp hg
    exact (hB s g).mpr ⟨a,ha.trans hrs,h⟩
  · intro g hg
    obtain ⟨a,ha,p⟩ := (hB 0 g).mp hg
    exact (p.zero_eq (by rintro t x y ⟨i,hi,_⟩; omega) (by omega)).symm
  · intro g
    obtain ⟨i,rfl⟩ := he g
    refine ⟨i+1,(hB _ _).mpr ⟨i+1,le_rfl,CostWalk.single ?_⟩⟩
    exact ⟨i,rfl,Or.inl (mul_one _)⟩

def ofCountable (G : Type*) [Group G] [Countable G] : ProperGroupBalls G :=
  ofEnumeration (Classical.choose (exists_surjective_nat G))
    (Classical.choose_spec (exists_surjective_nat G))

variable {X : Type*} [MulAction G X] [MeasurableSpace X] [MeasurableEq X] [Countable G]

/-- A proper length induces uniformly finite Borel orbit balls for any Borel action. -/
def toBorelNear (B : ProperGroupBalls G) (hact : BorelAction G X) : BorelNear X := by
  classical
  let e := Classical.choose (exists_surjective_nat G)
  have he := Classical.choose_spec (exists_surjective_nat G)
  refine {
    near := fun r x y => ∃ g ∈ B.ball r, g • x = y
    refl := fun r x => ⟨1,B.one_mem r,one_smul _ _⟩
    symm := ?_
    mono := by
      rintro r s hrs x y ⟨g,hg,hxy⟩
      exact ⟨g,B.mono hrs hg,hxy⟩
    triangle := ?_
    zero := ?_
    borel := ?_
    moves := fun i x => e i • x
    measurable_moves := fun i => hact (e i)
    moves_cover := ?_
    uniformly_finite := ?_ }
  · rintro r x y ⟨g,hg,rfl⟩
    exact ⟨g⁻¹,B.inv_mem hg,inv_smul_smul _ _⟩
  · rintro r s x y z ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨h*g,B.mul_mem hg hh,mul_smul _ _ _⟩
  · rintro x y ⟨g,hg,rfl⟩
    rw [B.zero hg, one_smul]
  · intro r
    have heq : {p : X×X | ∃ g ∈ B.ball r, g • p.1 = p.2} =
        ⋃ g : (B.ball r : Set G), {p : X×X | g.val • p.1 = p.2} := by
      ext p
      simp only [mem_setOf_eq,mem_iUnion]
      exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,h⟩,fun ⟨g,h⟩ => ⟨g,g.property,h⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun g => measurableSet_eq_fun
      ((hact g.val).comp measurable_fst) measurable_snd
  · rintro r x y ⟨g,_,hxy⟩
    obtain ⟨i,hig⟩ := he g
    refine ⟨i,?_⟩
    change e i • x = y
    change e i = g at hig
    rw [hig,hxy]
  · refine fun r => ⟨(B.ball r).card,fun x => ⟨(B.ball r).image (fun g => g • x),
      Finset.card_image_le,?_⟩⟩
    rintro y ⟨g,hg,rfl⟩
    exact Finset.mem_image_of_mem _ hg

theorem toBorelNear_iff (B : ProperGroupBalls G) (hact : BorelAction G X) (r : ℕ) (x y : X) :
    (B.toBorelNear hact).near r x y ↔ ∃ g ∈ B.ball r, g • x = y := Iff.rfl

theorem near_smul (B : ProperGroupBalls G) (hact : BorelAction G X)
    {r : ℕ} {g : G} (hg : g ∈ B.ball r) (x : X) :
    (B.toBorelNear hact).near r x (g • x) := ⟨g,hg,rfl⟩

theorem toBorelNear_iff_orbit (B : ProperGroupBalls G) (hact : BorelAction G X) (x y : X) :
    (∃ r, (B.toBorelNear hact).near r x y) ↔ orbitRel G x y := by
  constructor
  · rintro ⟨r,g,_,he⟩
    exact ⟨g,he⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨r,hg⟩ := B.exhaustive g
    exact ⟨r,B.near_smul hact hg x⟩

theorem wordNear_controlled (B : ProperGroupBalls G) (A : Finset G) (hA : SymmetricMoves A)
    (hact : BorelAction G X) (r : ℕ) : ∃ s, ∀ ⦃x y : X⦄,
    (wordNear A hA hact).near r x y → (B.toBorelNear hact).near s x y := by
  obtain ⟨s,hs⟩ := B.finite_subset (wordBall A r)
  refine ⟨s,?_⟩
  rintro x y ⟨a,ha,p⟩
  obtain ⟨g,hg,rfl⟩ := p.exists_wordBall A (by rintro t u v ⟨rfl,d,hd,he⟩; exact ⟨by omega,d,hd,he⟩)
  exact B.near_smul hact (hs g (wordBall_mono A ha hg)) x

theorem wordNear_smul_bounded (A : Finset G) (hA : SymmetricMoves A)
    (hgen : Subgroup.closure (A : Set G) = ⊤) (hact : BorelAction G X) (g : G) :
    ∃ r, ∀ x : X, (wordNear A hA hact).near r x (g • x) := by
  let D := wordNear A hA hact
  have hg : g ∈ Subgroup.closure (A : Set G) := hgen.symm ▸ (Subgroup.mem_top g)
  apply Subgroup.closure_induction (p := fun g _ => ∃ r, ∀ x : X, D.near r x (g • x)) _ _ _ _ hg
  · exact fun a ha => ⟨1, wordNear_generator A hA hact ha⟩
  · exact ⟨0,fun x => by simpa only [one_smul] using D.refl 0 x⟩
  · rintro g h _ _ ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨s+r,fun x => by simpa only [mul_smul] using D.triangle (hs x) (hr (h • x))⟩
  · rintro g _ ⟨r,hr⟩
    exact ⟨r,fun x => by simpa only [smul_inv_smul] using D.symm r (hr (g⁻¹ • x))⟩

theorem controlled_by_wordNear (B : ProperGroupBalls G) (A : Finset G) (hA : SymmetricMoves A)
    (hgen : Subgroup.closure (A : Set G) = ⊤) (hact : BorelAction G X) (r : ℕ) : ∃ s, ∀ ⦃x y : X⦄,
    (B.toBorelNear hact).near r x y → (wordNear A hA hact).near s x y := by
  classical
  choose k hk using wordNear_smul_bounded A hA hgen hact
  refine ⟨(B.ball r).sup k,?_⟩
  rintro x y ⟨g,hg,rfl⟩
  exact (wordNear A hA hact).mono (Finset.le_sup hg) (hk g x)

end ProperGroupBalls

variable {X : Type*} [MeasurableSpace X]

theorem asdim_of_two_near_comparisons (D B : BorelNear X) {A : Set X} {d : ℕ}
    (hDB : ∀ r : ℕ, ∃ s : ℕ, ∀ ⦃x y⦄, D.near r x y → B.near s x y)
    (hBD : ∀ s : ℕ, ∃ r : ℕ, ∀ ⦃x y⦄, B.near s x y → D.near r x y)
    (hA : BorelAsdimLE B d A) : BorelAsdimLE D d A := by
  intro r
  obtain ⟨s,hs⟩ := hDB r
  obtain ⟨U,R,hUA,hUm,hUcov,hUbound⟩ := hA s
  obtain ⟨R',hR'⟩ := hBD R
  refine ⟨U,R',hUA,hUm,hUcov,fun i x y hxy => ?_⟩
  exact hR' (hUbound i (D.comp_mono_near B (fun _ _ _ _ h => hs h) hxy))

theorem coreExhaustion_of_two_near_comparisons (D B : BorelNear X)
    (hDB : ∀ r : ℕ, ∃ s : ℕ, ∀ ⦃x y⦄, D.near r x y → B.near s x y)
    (hBD : ∀ s : ℕ, ∃ r : ℕ, ∀ ⦃x y⦄, B.near s x y → D.near r x y)
    (hB : HasCoreExhaustion B) : HasCoreExhaustion D := by
  obtain ⟨d,K,hKm,hK,hKcov,hKd⟩ := hB
  exact ⟨d,K,hKm,hK,hKcov,fun j => asdim_of_two_near_comparisons D B hDB hBD (hKd j)⟩

end LocalHirschHyperfinite

end

/- Source: HirschProof.ClopenDimension -/
section

set_option autoImplicit false
noncomputable section

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite

section FiniteTests

variable {G X : Type*} [Group G] [MulAction G X]

theorem testComponent_mono {K L : Finset G} (hKL : K ⊆ L) {A B : Set X} (hAB : A ⊆ B)
    {x y : X} (h : TestComponent K A x y) : TestComponent L B x y := by
  have hEdge : TestEdge K A ≤ TestEdge L B := by
    rintro u v ⟨hu,hv,g,hg,he⟩
    exact ⟨hAB hu,hAB hv,g,hKL hg,he⟩
  exact ⟨hAB h.1,Relation.ReflTransGen.mono hEdge x y h.2⟩

theorem testComponent_end {K : Finset G} {A : Set X} {x y : X}
    (h : TestComponent K A x y) : y ∈ A := by
  obtain ⟨hx,p⟩ := h
  cases p with
  | refl => exact hx
  | tail _ he => exact he.2.1

theorem testComponent_symm {K : Finset G} (hK : SymmetricMoves K)
    {A : Set X} {x y : X} (h : TestComponent K A x y) : TestComponent K A y x := by
  refine ⟨testComponent_end h,?_⟩
  have he : Symmetric (TestEdge K A) := by
    rintro u v ⟨hu,hv,g,hg,rfl⟩
    exact ⟨hv,hu,g⁻¹,hK hg,inv_smul_smul _ _⟩
  have rev {u v : X} (p : Relation.ReflTransGen (TestEdge K A) u v) :
      Relation.ReflTransGen (TestEdge K A) v u := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact (Relation.ReflTransGen.single (he e)).trans ih
  exact rev h.2

theorem testComponent_trans {K : Finset G} {A : Set X} {x y z : X}
    (h : TestComponent K A x y) (h' : TestComponent K A y z) :
    TestComponent K A x z := ⟨h.1,h.2.trans h'.2⟩

theorem free_smul_injective
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1) (x : X) :
    Function.Injective (fun g : G => g • x) := by
  intro g h he
  change g • x = h • x at he
  have hg := hfree (h⁻¹*g) x (by rw [mul_smul,he,inv_smul_smul])
  simpa using congrArg (fun a : G => h*a) hg

section Topology
variable [TopologicalSpace X]
variable (hact : ∀ g : G, Continuous (fun x : X => g • x))
variable (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)

include hact in
theorem isClopen_translate (g : G) {A : Set X} (hA : IsClopen A) :
    IsClopen ((fun x : X => g • x) '' A) := by
  have he : (fun x : X => g • x) '' A = (fun x : X => g⁻¹ • x) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,inv_smul_smul] using hy
    · intro hx
      exact ⟨g⁻¹ • x,hx,smul_inv_smul _ _⟩
  rw [he]
  exact hA.preimage (hact _)

include hact hfree in
/-- A bounded component is determined by the membership pattern of its finite displacement set. -/
theorem isClopen_testComponent {K V : Finset G} {A : Set X} (hA : IsClopen A)
    (hV : ∀ x y, TestComponent K A x y → ∃ g ∈ V, g • x = y)
    (g : G) : IsClopen {x | TestComponent K A x (g • x)} := by
  classical
  let I := ({1} ∪ V : Finset G)
  let C (x : X) : Set X := ⋂ t : (I : Set G),
    if t.val • x ∈ A then (fun y : X => t.val • y) ⁻¹' A
    else ((fun y : X => t.val • y) ⁻¹' A)ᶜ
  have hC (x : X) : IsClopen (C x) := by
    apply isClopen_iInter_of_finite
    intro t
    split
    · exact hA.preimage (hact _)
    · exact (hA.preimage (hact _)).compl
  have hxC (x : X) : x ∈ C x := by
    apply Set.mem_iInter.mpr
    intro t
    by_cases ht : t.val • x ∈ A <;> simp [ht]
  have agree {x y : X} (h : y ∈ C x) (t : G) (ht : t ∈ I) : t • x ∈ A ↔ t • y ∈ A := by
    have hh := Set.mem_iInter.mp h ⟨t,ht⟩
    by_cases htx : t • x ∈ A <;> simp_all
  have move {x y : X} (h : y ∈ C x) :
      TestComponent K A x (g • x) ↔ TestComponent K A y (g • y) := by
    suffices aux : ∀ (u v : X),
        (∀ t ∈ I, t • u ∈ A ↔ t • v ∈ A) →
        TestComponent K A u (g • u) → TestComponent K A v (g • v) by
      exact ⟨aux x y (agree h),aux y x (fun t ht => (agree h t ht).symm)⟩
    intro u v hp hu
    have hv : v ∈ A := by
      have h1 := hp 1 (by simp [I])
      simpa only [one_smul] using h1.mp (by simpa only [one_smul] using hu.1)
    refine ⟨hv,?_⟩
    have tr {w : X} (p : Relation.ReflTransGen (TestEdge K A) u w) :
        ∀ a : G, a • u = w → Relation.ReflTransGen (TestEdge K A) v (a • v) := by
      induction p with
      | refl =>
        intro a ha
        rw [hfree a u ha,one_smul]
      | @tail z w p e ih =>
        intro b hb
        obtain ⟨a,ha,haz⟩ := hV _ _ ⟨hu.1,p⟩
        obtain ⟨t,ht,hte⟩ := e.2.2
        have hbV : b ∈ V := by
          obtain ⟨j,hj,hje⟩ := hV _ _ ⟨hu.1,p.tail e⟩
          exact (free_smul_injective hfree u (hje.trans hb.symm)) ▸ hj
        have hba : t*a = b := free_smul_injective hfree u (by
          change (t*a) • u = b • u
          rw [mul_smul,haz,hte,hb])
        apply (ih a haz).tail
        refine ⟨(hp a (Finset.mem_union_right _ ha)).mp (haz ▸ e.1),
          (hp b (Finset.mem_union_right _ hbV)).mp (hb ▸ e.2.1),t,ht,?_⟩
        rw [← mul_smul,hba]
    exact tr hu.2 g rfl
  constructor
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset ((hC x).2.mem_nhds (hxC x)) (fun y hy => fun h =>
      hx ((move hy).mpr h))
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset ((hC x).2.mem_nhds (hxC x)) (fun y hy => (move hy).mp hx)

variable [T2Space X] [CompactSpace X]

include hact hfree in
/-- A finite clopen cover separates every point from its translates by a finite set of
nonidentity moves. -/
theorem exists_clopen_move_separation
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U}) (V : Finset G) :
    ∃ n : ℕ, ∃ U : Fin n → Set X, (∀ i, IsClopen (U i)) ∧
      (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i x, x ∈ U i → ∀ g ∈ V, g ≠ 1 → g • x ∉ U i := by
  classical
  have localCover (x : X) : ∃ U : Set X, IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ g ∈ V, g ≠ 1 → g • y ∉ U := by
    have oneMove (g : {g : (V : Set G) // g.val ≠ 1}) :
        ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, (g.val.val : G) • y ∉ U := by
      have hne : x ≠ (g.val.val : G) • x := fun h => g.property (hfree _ _ h.symm)
      obtain ⟨A,B,hA,hB,hxA,hxB,hd⟩ := t2_separation hne
      have hxAB : x ∈ A ∩ (fun y : X => (g.val.val : G) • y) ⁻¹' B := ⟨hxA,hxB⟩
      obtain ⟨U,hU,hxU,hu⟩ :=
        hbasis.exists_subset_of_mem_open hxAB (hA.inter (hB.preimage (hact _)))
      exact ⟨U,hU,hxU,fun y hy hgy => Set.disjoint_left.mp hd (hu hgy).1 (hu hy).2⟩
    choose T hT hxT ht using oneMove
    refine ⟨⋂ g, T g,isClopen_iInter_of_finite hT,Set.mem_iInter.mpr hxT,?_⟩
    intro y hy g hg hne hgy
    exact ht ⟨⟨g,hg⟩,hne⟩ y (Set.mem_iInter.mp hy _) (Set.mem_iInter.mp hgy _)
  choose U hU hxU ht using localCover
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hU x).2)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  let e := s.equivFin
  refine ⟨s.card,fun i => U (e.symm i).val,fun i => hU _,fun x => ?_,?_⟩
  · obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨e ⟨y,hy⟩,by simpa using hxy⟩
  · intro i
    exact ht _


include hact hfree in
/-- Bounded clopen components have a clopen transversal. -/
theorem exists_clopen_component_transversal
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    {K V : Finset G} (hK : SymmetricMoves K) {A : Set X} (hA : IsClopen A)
    (hV : ∀ x y, TestComponent K A x y → ∃ g ∈ V, g • x = y) :
    ∃ S : Set X, IsClopen S ∧ S ⊆ A ∧ ∀ x ∈ A, ∃! y, y ∈ S ∧ TestComponent K A x y := by
  classical
  obtain ⟨n,C,hC,hcov,hsep⟩ := exists_clopen_move_separation hact hfree hbasis V
  let L (i : Fin n) := ⋃ j : {j : Fin n // j < i}, C j.val
  let T (i : Fin n) := (A ∩ C i) ∩
    ⋂ g : (V : Set G), ({x | TestComponent K A x (g.val • x)} ∩
      (fun x : X => g.val • x) ⁻¹' L i)ᶜ
  let S := ⋃ i, T i
  have hL (i : Fin n) : IsClopen (L i) := isClopen_iUnion_of_finite fun j => hC j.val
  have hm {x : X} : x ∈ S ↔ x ∈ A ∧ ∃ i, x ∈ C i ∧
      ∀ y, TestComponent K A x y → ∀ j < i, y ∉ C j := by
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      refine ⟨hi.1.1,i,hi.1.2,?_⟩
      intro y hy j hj hyj
      obtain ⟨g,hg,rfl⟩ := hV _ _ hy
      exact Set.mem_iInter.mp hi.2 ⟨g,hg⟩ ⟨hy,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hyj⟩⟩
    · rintro ⟨hx,i,hi,h⟩
      refine Set.mem_iUnion.mpr ⟨i,⟨hx,hi⟩,Set.mem_iInter.mpr ?_⟩
      rintro g ⟨hg,hl⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hl
      exact h _ hg _ j.property hj
  refine ⟨S,?_,fun x hx => (hm.mp hx).1,?_⟩
  · exact isClopen_iUnion_of_finite fun i => (hA.inter (hC i)).inter
      (isClopen_iInter_of_finite fun g =>
        ((isClopen_testComponent hact hfree hA hV g.val).inter
          ((hL i).preimage (hact _))).compl)
  · intro x hx
    let p (m : ℕ) := ∃ (i : Fin n) (y : X), i.val = m ∧ TestComponent K A x y ∧ y ∈ C i
    have he : ∃ m, p m := by
      obtain ⟨i,hi⟩ := hcov x
      exact ⟨i.val,i,x,rfl,⟨hx,.refl⟩,hi⟩
    obtain ⟨i,y,hmin,hxy,hyi⟩ := Nat.find_spec he
    have hsmall : ∀ z, TestComponent K A y z → ∀ j < i, z ∉ C j := by
      intro z hyz j hj hz
      exact Nat.find_min he (show j.val < Nat.find he from hmin ▸ hj)
        ⟨j,z,rfl,testComponent_trans hxy hyz,hz⟩
    refine ⟨y,⟨hm.mpr ⟨testComponent_end hxy,i,hyi,hsmall⟩,hxy⟩,?_⟩
    rintro z ⟨hzS,hxz⟩
    obtain ⟨_,j,hzj,hj⟩ := hm.mp hzS
    have hyz := testComponent_trans (testComponent_symm hK hxy) hxz
    have hzy := testComponent_symm hK hyz
    have hij : i = j := le_antisymm (le_of_not_gt (fun hlt => hsmall z hyz j hlt hzj))
      (le_of_not_gt (fun hlt => hj y hzy i hlt hyi))
    subst j
    obtain ⟨g,hg,hgz⟩ := hV y z hyz
    have h1 : g = 1 := by
      by_contra hn
      exact hsep i y hyi g hg hn (hgz ▸ hzj)
    simpa only [h1,one_smul] using hgz.symm

end Topology
end FiniteTests

section OrbitCovers

variable {G X : Type*} [Group G] [MulAction G X]

/-- The ordinary finite-cover definition for the left translation action of the group. -/
def OrdinaryGroupAsdimLE (B : ProperGroupBalls G) (d : ℕ) : Prop :=
  ∀ r : ℕ, ∃ U : Fin (d+1) → Set G, ∃ R : ℕ,
    (∀ g, ∃ i, g ∈ U i) ∧ ∀ i g h, TestComponent (B.ball r) (U i) g h →
      ∃ k ∈ B.ball R, k*g = h

variable [TopologicalSpace X]

/-- A finite clopen cover whose components are bounded in a specified orbit metric. -/
def ClopenBallCover (B : ProperGroupBalls G) (d r R : ℕ) (A : Set X) : Prop :=
  ∃ U : Fin (d+1) → Set X, (∀ i, IsClopen (U i)) ∧ (∀ i, U i ⊆ A) ∧
    (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i x y, TestComponent (B.ball r) (U i) x y →
      ∃ g ∈ B.ball R, g • x = y

variable [T2Space X] [CompactSpace X]

/-- On a clopen set of bounded components, a clopen transversal makes an ordinary
group cover usable with the same number of colors. -/
theorem clopen_cover_on_bounded_components (B : ProperGroupBalls G)
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    {A : Set X} (hA : IsClopen A) {s t r R d : ℕ} (hrs : r ≤ s)
    (hAcomp : ∀ x y, TestComponent (B.ball s) A x y → ∃ g ∈ B.ball t, g • x = y)
    (U : Fin (d+1) → Set G) (hU : ∀ g, ∃ i, g ∈ U i)
    (hUR : ∀ i g h, TestComponent (B.ball r) (U i) g h → ∃ k ∈ B.ball R, k*g = h) :
    ClopenBallCover B d r R A := by
  classical
  let K := B.ball s
  have hK : SymmetricMoves K := fun _ h => B.inv_mem h
  obtain ⟨S,hS,hSA,hSuni⟩ := exists_clopen_component_transversal hact hfree hbasis hK hA hAcomp
  let Q (g : G) : Set X := {x | TestComponent K A x (g • x)}
  let V (i : Fin (d+1)) : Set X := ⋃ g : {g : (B.ball t : Set G) // g.val ∈ U i},
    (fun x : X => g.val.val • x) '' (S ∩ Q g.val.val)
  have hV (i : Fin (d+1)) {x : X} : x ∈ V i ↔ ∃ g ∈ B.ball t, g ∈ U i ∧
      ∃ a ∈ S, TestComponent K A a (g • a) ∧ g • a = x := by
    constructor
    · intro hx
      obtain ⟨g,a,ha,he⟩ := Set.mem_iUnion.mp hx
      exact ⟨g.val.val,g.val.property,g.property,a,ha.1,ha.2,he⟩
    · rintro ⟨g,hg,hgi,a,ha,haq,hax⟩
      exact Set.mem_iUnion.mpr ⟨⟨⟨g,hg⟩,hgi⟩,a,⟨ha,haq⟩,hax⟩
  have hVA (i : Fin (d+1)) : V i ⊆ A := by
    intro x hx
    obtain ⟨g,_,_,a,_,hac,rfl⟩ := (hV i).mp hx
    exact testComponent_end hac
  refine ⟨V,fun i => isClopen_iUnion_of_finite (fun g =>
    isClopen_translate hact g.val.val (hS.inter (isClopen_testComponent hact hfree hA hAcomp _))),
    hVA,?_,?_⟩
  · intro x hx
    obtain ⟨a,⟨ha,hxa⟩,_⟩ := hSuni x hx
    have hax := testComponent_symm hK hxa
    obtain ⟨g,hg,hgx⟩ := hAcomp _ _ hax
    obtain ⟨i,hi⟩ := hU g
    exact ⟨i,(hV i).mpr ⟨g,hg,hi,a,ha,hgx.symm ▸ hax,hgx⟩⟩
  · intro i x y hxy
    have hs (w : X) (h : TestComponent (B.ball r) (V i) x w) : TestComponent K A x w :=
      testComponent_mono (B.mono hrs) (hVA i) h
    obtain ⟨a,_,huni⟩ := hSuni x (hVA i hxy.1)
    have hc (w : X) (hw : TestComponent (B.ball r) (V i) x w) :
        ∃ g ∈ U i, g • a = w := by
      obtain ⟨g,_,hgi,b,hb,hbw,hgb⟩ := (hV i).mp (testComponent_end hw)
      have hwb : TestComponent K A w b := testComponent_symm hK (hgb ▸ hbw)
      have hba := huni b ⟨hb,testComponent_trans (hs w hw) hwb⟩
      exact ⟨g,hgi,by simpa only [hba] using hgb⟩
    obtain ⟨g,hgi,hgx⟩ := hc x ⟨hxy.1,.refl⟩
    obtain ⟨l,hli,hly⟩ := hc y hxy
    have geodesic {w : X} (p : Relation.ReflTransGen (TestEdge (B.ball r) (V i)) x w) :
        ∀ j : G, j • a = w → Relation.ReflTransGen (TestEdge (B.ball r) (U i)) g j := by
      induction p with
      | refl =>
        intro j hj
        have hgj := free_smul_injective hfree a (hgx.trans hj.symm)
        rw [← hgj]
      | @tail w z p e ih =>
        intro j hj
        obtain ⟨k,hki,hkw⟩ := hc w ⟨hxy.1,p⟩
        obtain ⟨l,hli',hlz⟩ := hc z ⟨hxy.1,p.tail e⟩
        obtain ⟨t,ht,htz⟩ := e.2.2
        have hjl := free_smul_injective hfree a (hj.trans hlz.symm)
        have htk := free_smul_injective hfree a (show (t*k) • a = j • a by
          rw [mul_smul,hkw,htz,hj])
        exact (ih k hkw).tail ⟨hki,hjl.symm ▸ hli',t,ht,htk⟩
    obtain ⟨k,hk,hkl⟩ := hUR i g l ⟨hgi,geodesic hxy.2 l hly⟩
    exact ⟨k,hk,by rw [← hgx,← mul_smul,hkl,hly]⟩

end OrbitCovers

section Sharpening
variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable (B : ProperGroupBalls G)

omit [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] in
private theorem flat_HirschProof_ClopenDimension_orbitBall_component_iff [MeasurableSpace X] [MeasurableEq X]
    (hact : BorelAction G X) (r : ℕ) (A : Set X) (x y : X) :
    (B.toBorelNear hact).comp r A x y ↔ TestComponent (B.ball r) A x y := Iff.rfl

omit [Countable G] [T2Space X] [SecondCountableTopology X] in
private theorem flat_HirschProof_ClopenDimension_clopenBallCover_empty (d r R : ℕ) : ClopenBallCover B d r R (∅ : Set X) :=
  ⟨fun _ => ∅,fun _ => isClopen_empty,fun _ => Subset.rfl,fun _ h => h.elim,
    fun _ _ _ h => h.1.elim⟩

private theorem flat_HirschProof_ClopenDimension_clopenBallCover_union (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {d r a b : ℕ} {A C : Set X}
    (hA : ClopenBallCover B d r a A) (hC : ClopenBallCover B d (r+a+r) b C) :
    ClopenBallCover B d r (2*(b+r+a)) (A ∪ C) := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have hm : BorelAction G X := fun g => (hact g).measurable
  obtain ⟨U,hU,hUA,hAU,hUb⟩ := hA
  obtain ⟨V,hV,hVC,hCV,hVb⟩ := hC
  refine ⟨fun i => U i ∪ V i,fun i => (hU i).union (hV i),
    fun i => union_subset_union (hUA i) (hVC i),?_,?_⟩
  · rintro x (hx|hx)
    · obtain ⟨i,hi⟩ := hAU x hx
      exact ⟨i,Or.inl hi⟩
    · obtain ⟨i,hi⟩ := hCV x hx
      exact ⟨i,Or.inr hi⟩
  · intro i x y hxy
    let D := B.toBorelNear hm
    have hUb' : D.boundComp (U i) r a := fun {u v} h =>
      hUb i u v ((flat_HirschProof_ClopenDimension_orbitBall_component_iff B hm r (U i) u v).mp h)
    have hVb' : D.boundComp (V i) (r+a+r) b := fun {u v} h =>
      hVb i u v ((flat_HirschProof_ClopenDimension_orbitBall_component_iff B hm (r+a+r) (V i) u v).mp h)
    exact D.boundComp_union_larger_scale hUb' hVb'
      ((flat_HirschProof_ClopenDimension_orbitBall_component_iff B hm r (U i ∪ V i) x y).mpr hxy)

end Sharpening

universe u

/-- CJMST's clopen dimension sharpening for compact metrizable spaces.
A finite strong bound can be sharpened to an ordinary group dimension bound. -/
theorem compactClopenDADLE_of_ordinary_of_finite {G : Type u} [Group G] [Countable G]
    (B : ProperGroupBalls G) {d d' : ℕ} (ho : OrdinaryGroupAsdimLE B d)
    (hf : CompactClopenDADLE G d') : CompactClopenDADLE G d := by
  classical
  intro X _ _ _ _ hbasis hact hfree K hK
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have hm : BorelAction G X := fun g => (hact g).measurable
  obtain ⟨r,hr⟩ := B.finite_subset K
  choose U R hU hUR using ho
  let m : ℕ → ℕ := Nat.rec 0 (fun _ a => 2*(R (r+a+r)+r+a))
  let T (n : ℕ) := r+m n+r
  let M := (Finset.range (d'+1)).sup T
  obtain ⟨W,hW,hWcover,N,hN⟩ := hf X hbasis hact hfree (B.ball M) (fun _ h => B.inv_mem h)
  let D := B.toBorelNear hm
  have hw (i : Fin (d'+1)) (x y : X) (h : TestComponent (B.ball M) (W i) x y) :
      ∃ g ∈ B.ball (M*N), g • x = y := by
    have finiteBound (z : X) : ∃ F : Finset X, F.card ≤ N ∧
        ∀ w, D.comp M (W i) z w → w ∈ F := by
      obtain ⟨F,hF,hh⟩ := hN i z
      exact ⟨F,hF,fun w hw => hh w ((flat_HirschProof_ClopenDimension_orbitBall_component_iff B hm M (W i) z w).mp hw)⟩
    exact D.boundComp_of_small finiteBound ((flat_HirschProof_ClopenDimension_orbitBall_component_iff B hm M (W i) x y).mpr h)
  let A (n : ℕ) := ⋃ i : Fin (d'+1), ⋃ _ : i.val < n, W i
  have hA0 : A 0 = ∅ := by
    ext x
    simp [A]
  have hAsucc {n : ℕ} (hn : n < d'+1) : A (n+1) = A n ∪ W ⟨n,hn⟩ := by
    ext x
    simp only [A,Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨i,hi,hx⟩
      by_cases h : i.val < n
      · exact Or.inl ⟨i,h,hx⟩
      · have hi' : i = ⟨n,hn⟩ := Fin.ext (by simp; omega)
        exact Or.inr (hi' ▸ hx)
    · rintro (⟨i,hi,hx⟩|hx)
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),hx⟩
      · exact ⟨⟨n,hn⟩,Nat.lt_succ_self n,hx⟩
  have hAtop : A (d'+1) = (Set.univ : Set X) := by
    ext x
    simp only [A,Set.mem_iUnion,Set.mem_univ,iff_true]
    obtain ⟨i,hi⟩ := hWcover x
    exact ⟨i,i.isLt,hi⟩
  have grow (n : ℕ) (hn : n ≤ d'+1) : ClopenBallCover B d r (m n) (A n) := by
    induction n with
    | zero => rw [hA0]; exact flat_HirschProof_ClopenDimension_clopenBallCover_empty B d r _
    | succ n ih =>
      have hlt : n < d'+1 := hn
      let i : Fin (d'+1) := ⟨n,hlt⟩
      have hT : T n ≤ M := Finset.le_sup (f := T) (Finset.mem_range.mpr hlt)
      have hnew : ClopenBallCover B d (T n) (R (T n)) (W i) :=
        clopen_cover_on_bounded_components B hact hfree hbasis (hW i) hT (hw i)
          (U (T n)) (hU (T n)) (hUR (T n))
      rw [hAsucc hlt]
      exact flat_HirschProof_ClopenDimension_clopenBallCover_union B hact (ih (Nat.le_of_succ_le hn)) hnew
  have htop := grow (d'+1) le_rfl
  rw [hAtop] at htop
  obtain ⟨V,hV,_,hVcover,hVcomp⟩ := htop
  refine ⟨V,hV,fun x => hVcover x (Set.mem_univ _),(B.ball (m (d'+1))).card,fun i x => ?_⟩
  refine ⟨(B.ball (m (d'+1))).image (fun g => g • x),Finset.card_image_le,?_⟩
  intro y hxy
  obtain ⟨g,hg,rfl⟩ := hVcomp i x y (testComponent_mono hr Subset.rfl hxy)
  exact Finset.mem_image_of_mem _ hg

end LocalHirschHyperfinite

end

/- Source: HirschProof.LocallyFiniteRadical -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set

def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

namespace IsLocallyFiniteGroup

variable {G H : Type*} [Group G] [Group H]

theorem finite_of_fg [Group.FG G] (h : IsLocallyFiniteGroup G) : Finite G := by
  letI : Finite (⊤ : Subgroup G) := h ⊤ Group.FG.out
  exact Finite.of_injective (fun g : G => (⟨g,Subgroup.mem_top g⟩ : (⊤ : Subgroup G)))
    (fun _ _ h' => congrArg Subtype.val h')

theorem fg_map (f : G →* H) (L : Subgroup G) (hL : L.FG) : (L.map f).FG := by
  rcases (Subgroup.fg_iff L).1 hL with ⟨s,rfl,hs⟩
  exact (Subgroup.fg_iff _).2 ⟨f '' s,(f.map_closure s).symm,hs.image _⟩

theorem of_injective (f : G →* H) (hf : Function.Injective f)
    (h : IsLocallyFiniteGroup H) : IsLocallyFiniteGroup G := by
  intro L hL
  letI : Finite (L.map f) := h _ (fg_map f L hL)
  exact Finite.of_injective (L.equivMapOfInjective f hf) (L.equivMapOfInjective f hf).injective

theorem subgroup (h : IsLocallyFiniteGroup G) (L : Subgroup G) :
    IsLocallyFiniteGroup L :=
  of_injective L.subtype L.subtype_injective h

theorem of_surjective (f : G →* H) (hf : Function.Surjective f)
    (h : IsLocallyFiniteGroup G) : IsLocallyFiniteGroup H := by
  classical
  intro L hL
  obtain ⟨s,hs,hsf⟩ := (Subgroup.fg_iff L).mp hL
  let j : H → G := fun x => Classical.choose (hf x)
  have hj (x : H) : f (j x) = x := Classical.choose_spec (hf x)
  let K := Subgroup.closure (j '' s)
  have hK : K.FG := (Subgroup.fg_iff K).2 ⟨_,rfl,hsf.image _⟩
  have himg : f '' (j '' s) = s := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      simpa only [hj] using hz
    · intro hx
      exact ⟨j x,⟨x,hx,rfl⟩,hj x⟩
  have hKL : K.map f = L := by
    change (Subgroup.closure (j '' s)).map f = L
    rw [f.map_closure,himg,hs]
  letI : Finite K := h K hK
  have hKMap : Finite (K.map f) := Finite.of_surjective
    (fun x : K => (⟨f x.val,⟨x.val,x.property,rfl⟩⟩ : K.map f)) (by
      rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩)
  exact hKL ▸ hKMap

theorem image (L : Subgroup G) (h : IsLocallyFiniteGroup L) (f : G →* H) :
    IsLocallyFiniteGroup (L.map f) := by
  let φ : L →* L.map f := {
    toFun := fun x => ⟨f x.val,⟨x.val,x.property,rfl⟩⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun _ _ => Subtype.ext (map_mul f _ _) }
  apply of_surjective φ _ h
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

/-- Locally finite groups are closed under extensions. -/
theorem extension (f : G →* H) (hk : IsLocallyFiniteGroup f.ker)
    (hr : IsLocallyFiniteGroup H) : IsLocallyFiniteGroup G := by
  intro L hL
  letI : Group.FG L := (Group.fg_iff_subgroup_fg L).2 hL
  let φ := f.comp L.subtype
  have hRange : φ.range = L.map f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  letI : Finite φ.range := hRange.symm ▸ hr _ (fg_map f L hL)
  letI : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  letI : Group.FG φ.ker := φ.ker.fg_of_index_ne_zero
  let ι : φ.ker →* f.ker := {
    toFun := fun g => ⟨g.val.val,g.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hι : Function.Injective ι := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun v : f.ker => v.val) h))
  exact (φ.finite_iff_finite_ker_range).2 ⟨finite_of_fg (of_injective ι hι hk),inferInstance⟩

theorem of_finite [Finite G] : IsLocallyFiniteGroup G :=
  fun _ _ => inferInstance

theorem sup_normal {L K : Subgroup G} [L.Normal] [K.Normal]
    (hL : IsLocallyFiniteGroup L) (hK : IsLocallyFiniteGroup K) :
    IsLocallyFiniteGroup (L ⊔ K : Subgroup G) := by
  let q : G →* G ⧸ L := QuotientGroup.mk' L
  let f : (L ⊔ K : Subgroup G) →* (L ⊔ K : Subgroup G).map q := {
    toFun := fun x => ⟨q x.val,⟨x.val,x.property,rfl⟩⟩
    map_one' := Subtype.ext (map_one q)
    map_mul' := fun _ _ => Subtype.ext (map_mul q _ _) }
  apply extension f
  · let ι : f.ker →* L := {
      toFun := fun x => ⟨x.val.val, (QuotientGroup.eq_one_iff _).1
        (congrArg Subtype.val x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    apply of_injective ι _ hL
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun v : L => v.val) hxy))
  · have hq : L.map q = ⊥ := (L.map_eq_bot_iff).2 (by
      change L ≤ (QuotientGroup.mk' L).ker
      simp)
    rw [Subgroup.map_sup,hq,bot_sup_eq]
    exact image K hK q

end IsLocallyFiniteGroup

section Radical
variable (G : Type*) [Group G]

def normalLocallyFiniteSubgroups : Set (Subgroup G) :=
  {L | L.Normal ∧ IsLocallyFiniteGroup L}

theorem nonempty_normalLocallyFiniteSubgroups : (normalLocallyFiniteSubgroups G).Nonempty :=
  ⟨⊥,inferInstance,IsLocallyFiniteGroup.of_finite⟩

theorem directed_normalLocallyFiniteSubgroups :
    DirectedOn (· ≤ ·) (normalLocallyFiniteSubgroups G) := by
  rintro L ⟨hLn,hL⟩ K ⟨hKn,hK⟩
  letI := hLn
  letI := hKn
  exact ⟨L ⊔ K,⟨inferInstance,IsLocallyFiniteGroup.sup_normal hL hK⟩,le_sup_left,le_sup_right⟩

def locallyFiniteRadical : Subgroup G := sSup (normalLocallyFiniteSubgroups G)

theorem mem_locallyFiniteRadical {g : G} :
    g ∈ locallyFiniteRadical G ↔ ∃ L ∈ normalLocallyFiniteSubgroups G, g ∈ L :=
  Subgroup.mem_sSup_of_directedOn (nonempty_normalLocallyFiniteSubgroups G)
    (directed_normalLocallyFiniteSubgroups G)

instance locallyFiniteRadical_normal : (locallyFiniteRadical G).Normal := by
  constructor
  intro g hg v
  obtain ⟨L,hL,hgL⟩ := (mem_locallyFiniteRadical G).mp hg
  exact (mem_locallyFiniteRadical G).mpr ⟨L,hL,hL.1.conj_mem g hgL v⟩

theorem le_locallyFiniteRadical {L : Subgroup G} (hn : L.Normal)
    (h : IsLocallyFiniteGroup L) : L ≤ locallyFiniteRadical G :=
  le_sSup ⟨hn,h⟩

theorem locallyFiniteRadical_locallyFinite : IsLocallyFiniteGroup (locallyFiniteRadical G) := by
  classical
  let N := locallyFiniteRadical G
  intro H hH
  obtain ⟨s,rfl⟩ := hH
  have hB : ∃ L ∈ normalLocallyFiniteSubgroups G, ∀ x ∈ s, (x : N).val ∈ L := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨L,hL⟩ := nonempty_normalLocallyFiniteSubgroups G
      exact ⟨L,hL,by simp⟩
    | @insert a t hat ih =>
      obtain ⟨L,hL,hxL⟩ := ih
      obtain ⟨K,hK,haK⟩ := (mem_locallyFiniteRadical G).1 a.property
      obtain ⟨P,hP,hLP,hKP⟩ := directed_normalLocallyFiniteSubgroups G L hL K hK
      refine ⟨P,hP,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hKP haK
      · exact hLP (hxL x hx)
  obtain ⟨L,hL,hs⟩ := hB
  have hsub : Subgroup.closure (s : Set N) ≤ L.comap N.subtype :=
    (Subgroup.closure_le _).2 (fun x hx => hs x hx)
  let ι : Subgroup.closure (s : Set N) →* L := {
    toFun := fun x => ⟨x.val.val,hsub x.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hι : Function.Injective ι := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun v : L => v.val) hxy))
  letI : Group.FG (Subgroup.closure (s : Set N)) :=
    (Group.fg_iff_subgroup_fg _).2 ⟨s,rfl⟩
  exact IsLocallyFiniteGroup.finite_of_fg (IsLocallyFiniteGroup.of_injective ι hι hL.2)

theorem normal_locallyFinite_in_radical_quotient_eq_bot
    (L : Subgroup (G ⧸ locallyFiniteRadical G)) (hn : L.Normal)
    (hL : IsLocallyFiniteGroup L) : L = ⊥ := by
  let R := locallyFiniteRadical G
  let π : G →* G ⧸ R := QuotientGroup.mk' R
  let K := L.comap π
  let f : K →* L := {
    toFun := fun x => ⟨π x.val,x.property⟩
    map_one' := Subtype.ext (map_one π)
    map_mul' := fun _ _ => Subtype.ext (map_mul π _ _) }
  let ι : f.ker →* R := {
    toFun := fun x => ⟨x.val.val, (QuotientGroup.eq_one_iff _).1
      (congrArg (fun v : L => v.val) x.property)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hι : Function.Injective ι := by
    intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun v : R => v.val) e))
  have hf : IsLocallyFiniteGroup K := IsLocallyFiniteGroup.extension f
    (IsLocallyFiniteGroup.of_injective ι hι (locallyFiniteRadical_locallyFinite G)) hL
  have hKR : K ≤ R := le_locallyFiniteRadical G (hn.comap π) hf
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective R y
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).2 (hKR hy))

end Radical

theorem map_commutator_derivedSeries {G : Type*} [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype = derivedSeries G (n+1) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype, derivedSeries_one]
  | succ n ih =>
    rw [derivedSeries_succ,Subgroup.map_commutator,ih]
    exact (derivedSeries_succ G (n+1)).symm

/-- A solvable torsion group becomes finite when finitely generated. -/
theorem finite_of_fg_torsion_solvable (G : Type*) [Group G] [Group.FG G]
    [Group.IsSolvable G] (hT : Monoid.IsTorsion G) : Finite G := by
  have general (n : ℕ) : ∀ (A : Type _) [Group A] [Group.FG A],
      derivedSeries A n = ⊥ → Monoid.IsTorsion A → Finite A := by
    induction n with
    | zero =>
      intro A _ _ hA _
      haveI : Subsingleton A := ⟨fun u v => by
        have hbot : (⊤ : Subgroup A) = ⊥ := hA
        have h (x : A) : x = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x)
        rw [h u,h v]⟩
      infer_instance
    | succ n ih =>
      intro A _ _ hA hT'
      let f : A →* Abelianization A := Abelianization.of
      have hfs : Function.Surjective f := QuotientGroup.mk'_surjective (commutator A)
      letI : Group.FG (Abelianization A) := Group.fg_of_surjective hfs
      letI : Finite (Abelianization A) := CommGroup.finite_of_fg_torsion _
        (IsTorsion.of_surjective hfs hT')
      letI : Finite f.range := Finite.of_injective (fun v : f.range => v.val) Subtype.val_injective
      letI : f.ker.FiniteIndex := inferInstance
      letI : Group.FG f.ker := inferInstance
      have hfK : f.ker = commutator A := Abelianization.ker_of A
      letI : Group.FG (commutator A) := hfK ▸ (inferInstance : Group.FG f.ker)
      have hC : derivedSeries (commutator A) n = ⊥ := by
        apply Subgroup.map_subtype_inj.mp
        rw [map_commutator_derivedSeries,Subgroup.map_bot,hA]
      have hfin : Finite (commutator A) := ih _ hC (IsTorsion.subgroup hT' _)
      exact f.finite_iff_finite_ker_range.2 ⟨hfK.symm ▸ hfin,inferInstance⟩
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := G)
  exact general n G hn hT

theorem locallyFinite_of_torsion_solvable (G : Type*) [Group G] [Group.IsSolvable G]
    (hT : Monoid.IsTorsion G) : IsLocallyFiniteGroup G := by
  intro H hH
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hH
  exact finite_of_fg_torsion_solvable H (IsTorsion.subgroup hT H)

theorem normal_torsion_in_radical_quotient_eq_bot (G : Type*) [Group G] [Group.IsSolvable G]
    (H : Subgroup (G ⧸ locallyFiniteRadical G)) (hn : H.Normal)
    (hT : Monoid.IsTorsion H) : H = ⊥ :=
  normal_locallyFinite_in_radical_quotient_eq_bot G H hn (locallyFinite_of_torsion_solvable H hT)

end LocalHirschHyperfinite

end

/- Source: HirschProof.ClopenPacking -/
section

set_option autoImplicit false
noncomputable section

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite

section Translates
variable {G X : Type*} [Group G] [MulAction G X]

/-- The union of translates by a finite collection of group elements. -/
def moveThickening (B : Finset G) (A : Set X) : Set X :=
  {x | ∃ g ∈ B, ∃ z ∈ A, g • z = x}

theorem moveThickening_mono {B : Finset G} {A C : Set X}
    (h : A ⊆ C) : moveThickening B A ⊆ moveThickening B C := by
  rintro x ⟨g,hg,z,hz,rfl⟩
  exact ⟨g,hg,z,h hz,rfl⟩

theorem moveThickening_mono_moves {B C : Finset G} (h : B ⊆ C) (A : Set X) :
    moveThickening B A ⊆ moveThickening C A := by
  rintro x ⟨g,hg,z,hz,rfl⟩
  exact ⟨g,h hg,z,hz,rfl⟩

theorem subset_moveThickening {B : Finset G} (h1 : 1 ∈ B) (A : Set X) :
    A ⊆ moveThickening B A := fun x hx => ⟨1,h1,x,hx,one_smul _ _⟩

theorem isClopen_moveThickening [TopologicalSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (B : Finset G) {A : Set X} (hA : IsClopen A) :
    IsClopen (moveThickening B A) := by
  have he : moveThickening B A = ⋃ g : (B : Set G), (fun x : X => g.val • x) '' A := by
    ext x
    simp only [moveThickening,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_image]
    exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,h⟩,fun ⟨g,h⟩ => ⟨g.val,g.property,h⟩⟩
  rw [he]
  exact isClopen_iUnion_of_finite fun g => isClopen_translate hact g.val hA

def MoveIndependent (B : Finset G) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ g ∈ B, g ≠ 1 → g • x ∉ A

theorem MoveIndependent.mono {B : Finset G} {A C : Set X} (h : MoveIndependent B C)
    (hs : A ⊆ C) : MoveIndependent B A :=
  fun x hx g hg hn he => h x (hs hx) g hg hn (hs he)

private def flat_HirschProof_ClopenPacking_separatedCenterSet (B : Finset G) : List (Set X) → Set X
  | [] => ∅
  | U::V =>
    let S := flat_HirschProof_ClopenPacking_separatedCenterSet B V
    S ∪ (U \ moveThickening B S)

private theorem flat_HirschProof_ClopenPacking_separatedCenterSet_spec [TopologicalSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {B : Finset G} (hB : SymmetricMoves B) (h1 : 1 ∈ B)
    {L : List (Set X)} (hcl : ∀ U ∈ L, IsClopen U)
    (hsep : ∀ U ∈ L, MoveIndependent B U) :
    IsClopen (flat_HirschProof_ClopenPacking_separatedCenterSet B L) ∧ MoveIndependent B (flat_HirschProof_ClopenPacking_separatedCenterSet B L) ∧
      ∀ U ∈ L, U ⊆ moveThickening B (flat_HirschProof_ClopenPacking_separatedCenterSet B L) := by
  induction L with
  | nil =>
    exact ⟨isClopen_empty,fun _ hx => hx.elim,fun _ h => (List.not_mem_nil h).elim⟩
  | cons U L ih =>
    obtain ⟨hclS,hsepS,hcover⟩ := ih
      (fun A hA => hcl A (List.mem_cons_of_mem U hA))
      (fun A hA => hsep A (List.mem_cons_of_mem U hA))
    let S := flat_HirschProof_ClopenPacking_separatedCenterSet B L
    let T := U \ moveThickening B S
    change IsClopen (S ∪ T) ∧ MoveIndependent B (S ∪ T) ∧
      ∀ A ∈ U::L, A ⊆ moveThickening B (S ∪ T)
    refine ⟨hclS.union ((hcl U List.mem_cons_self).diff (isClopen_moveThickening hact B hclS)),?_,?_⟩
    · rintro x (hx|hx) g hg hne (hgx|hgx)
      · exact hsepS x hx g hg hne hgx
      · exact hgx.2 ⟨g,hg,x,hx,rfl⟩
      · exact hx.2 ⟨g⁻¹,hB hg,g • x,hgx,inv_smul_smul _ _⟩
      · exact hsep U List.mem_cons_self x hx.1 g hg hne hgx.1
    · intro A hA x hx
      rcases List.mem_cons.mp hA with rfl|hA
      · by_cases he : x ∈ moveThickening B S
        · exact moveThickening_mono subset_union_left he
        · exact subset_moveThickening h1 (S ∪ T) (Or.inr ⟨hx,he⟩)
      · exact moveThickening_mono subset_union_left (hcover _ hA hx)

/-- A finite symmetric neighborhood admits a clopen separated and covering center set. -/
theorem exists_clopen_separated_centers [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    {B : Finset G} (hB : SymmetricMoves B) (h1 : 1 ∈ B) :
    ∃ S : Set X, IsClopen S ∧ MoveIndependent B S ∧ moveThickening B S = univ := by
  classical
  obtain ⟨n,U,hU,hcover,hind⟩ := exists_clopen_move_separation hact hfree hbasis B
  let L := List.ofFn U
  have hL : ∀ A ∈ L, ∃ i, U i = A := fun A hA => List.mem_ofFn.mp hA
  obtain ⟨hcl,hsep,hcov⟩ := flat_HirschProof_ClopenPacking_separatedCenterSet_spec hact hB h1
    (fun A hA => by obtain ⟨i,rfl⟩ := hL A hA; exact hU i)
    (fun A hA => by obtain ⟨i,rfl⟩ := hL A hA; exact hind i)
  refine ⟨flat_HirschProof_ClopenPacking_separatedCenterSet B L,hcl,hsep,Set.eq_univ_of_forall fun x => ?_⟩
  obtain ⟨i,hi⟩ := hcover x
  exact hcov (U i) (List.mem_ofFn.mpr ⟨i,rfl⟩) hi

end Translates

section Coloring

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

def activeMoves (L : Finset G) (A : Set X) (x : X) : Finset G := by
  classical
  exact L.filter fun g => g ≠ 1 ∧ g • x ∈ A

omit [TopologicalSpace X] in
theorem mem_activeMoves {L : Finset G} {A : Set X} {x : X} {g : G} :
    g ∈ activeMoves L A x ↔ g ∈ L ∧ g ≠ 1 ∧ g • x ∈ A := by
  classical
  exact Finset.mem_filter

private structure flat_HirschProof_ClopenPacking_ClopenMoveColoring (L : Finset G) (k : ℕ) (A : Set X) where
  color : Fin (k+1) → Set X
  clopen : ∀ i, IsClopen (color i)
  inside : ∀ i, color i ⊆ A
  covers : ∀ x ∈ A, ∃ i, x ∈ color i
  independent : ∀ i, MoveIndependent L (color i)
  disjoint : ∀ i j, i ≠ j → Disjoint (color i) (color j)

private def flat_HirschProof_ClopenPacking_ClopenMoveColoring.flat_HirschProof_ClopenPacking_empty (L : Finset G) (k : ℕ) :
    flat_HirschProof_ClopenPacking_ClopenMoveColoring (X := X) L k ∅ where
  color := fun _ => ∅
  clopen := fun _ => isClopen_empty
  inside := fun _ => Set.Subset.rfl
  covers := fun _ h => h.elim
  independent := fun _ _ h => h.elim
  disjoint := fun _ _ _ => Set.disjoint_left.mpr fun _ h => h.elim

open scoped Pointwise in
private theorem flat_HirschProof_ClopenPacking_ClopenMoveColoring.flat_HirschProof_ClopenPacking_extend
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {L : Finset G} (hL : SymmetricMoves L) {k : ℕ} {A V : Set X}
    (C : flat_HirschProof_ClopenPacking_ClopenMoveColoring L k A) (hVc : IsClopen V) (hVi : MoveIndependent L V)
    (hdeg : ∀ x ∈ V, (activeMoves L A x).card ≤ k) :
    Nonempty (flat_HirschProof_ClopenPacking_ClopenMoveColoring L k (A ∪ V)) := by
  classical
  let W (i : Fin (k+1)) : Set X := ⋂ g : {g : (L : Set G) // g.val ≠ 1},
    ((fun x : X => g.val.val • x) ⁻¹' C.color i)ᶜ
  let Cpast (i : Fin (k+1)) := ⋃ j : {j : Fin (k+1) // j < i}, W j.val
  let Vnew : Set X := V \ A
  let Q (i : Fin (k+1)) : Set X := (Vnew ∩ W i) \ Cpast i
  let D (i : Fin (k+1)) : Set X := C.color i ∪ Q i
  have hA : A = ⋃ i, C.color i := by
    ext x
    exact ⟨fun hx => Set.mem_iUnion.mpr (C.covers x hx),fun hx => by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact C.inside i hi⟩
  have hAc : IsClopen A := hA ▸ isClopen_iUnion_of_finite C.clopen
  have hW (i : Fin (k+1)) {x : X} : x ∈ W i ↔
      ∀ g ∈ L, g ≠ 1 → g • x ∉ C.color i := by
    constructor
    · intro hx g hg hne
      exact Set.mem_iInter.mp hx ⟨⟨g,hg⟩,hne⟩
    · intro hx
      exact Set.mem_iInter.mpr fun g => hx _ g.val.property g.property
  have hWc (i : Fin (k+1)) : IsClopen (W i) := isClopen_iInter_of_finite fun g =>
    ((C.clopen i).preimage (hact g.val.val)).compl
  have hasFresh (x : X) (hx : x ∈ V) : ∃ i : Fin (k+1), x ∈ W i := by
    by_contra! hn
    have used (i : Fin (k+1)) : ∃ g, g ∈ L ∧ g ≠ 1 ∧ g • x ∈ C.color i := by
      simpa only [hW,not_forall,not_not,exists_prop] using hn i
    choose f hfL hfne hfC using used
    let moves := activeMoves L A x
    have hm : Set.MapsTo f (↑(Finset.univ : Finset (Fin (k+1)))) (↑moves : Set G) :=
      fun i _ => mem_activeMoves.mpr ⟨hfL i,hfne i,C.inside i (hfC i)⟩
    have hi : Set.InjOn f (↑(Finset.univ : Finset (Fin (k+1)))) := by
      intro i _ j _ he
      by_contra hne
      exact Set.disjoint_left.mp (C.disjoint i j hne) (hfC i) (he.symm ▸ hfC j)
    have hcard := (Finset.card_le_card_of_injOn f hm hi).trans (hdeg x hx)
    simp at hcard
  refine ⟨⟨D,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact (C.clopen i).union (((hVc.diff hAc).inter (hWc i)).diff
      (isClopen_iUnion_of_finite fun j => hWc j.val))
  · rintro i x (hx|hx)
    · exact Or.inl (C.inside i hx)
    · exact Or.inr hx.1.1.1
  · intro x hx
    by_cases hxA : x ∈ A
    · obtain ⟨i,hi⟩ := C.covers x hxA
      exact ⟨i,Or.inl hi⟩
    · have hxV : x ∈ V := hx.resolve_left hxA
      let p (m : ℕ) := ∃ i : Fin (k+1), i.val = m ∧ x ∈ W i
      have he : ∃ m, p m := by
        obtain ⟨i,hi⟩ := hasFresh x hxV
        exact ⟨i.val,i,rfl,hi⟩
      obtain ⟨i,hi,hiW⟩ := Nat.find_spec he
      refine ⟨i,Or.inr ⟨⟨⟨hxV,hxA⟩,hiW⟩,?_⟩⟩
      intro hp
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
      exact Nat.find_min he (show j.val.val < Nat.find he from hi ▸ j.property) ⟨j.val,rfl,hj⟩
  · rintro i x (hx|hx) g hg hne (hgx|hgx)
    · exact C.independent i x hx g hg hne hgx
    · exact (hW i).mp hgx.1.2 g⁻¹ (hL hg) (inv_ne_one.mpr hne)
        (by simpa only [inv_smul_smul] using hx)
    · exact (hW i).mp hx.1.2 g hg hne hgx
    · exact hVi x hx.1.1.1 g hg hne hgx.1.1.1
  · intro i j hne
    apply Set.disjoint_left.mpr
    rintro x (hxi|hxi) (hxj|hxj)
    · exact Set.disjoint_left.mp (C.disjoint i j hne) hxi hxj
    · exact hxj.1.1.2 (C.inside i hxi)
    · exact hxi.1.1.2 (C.inside j hxj)
    · rcases lt_or_gt_of_ne hne with hij|hji
      · exact hxj.2 (Set.mem_iUnion.mpr ⟨⟨i,hij⟩,hxi.1.2⟩)
      · exact hxi.2 (Set.mem_iUnion.mpr ⟨⟨j,hji⟩,hxj.1.2⟩)

private theorem flat_HirschProof_ClopenPacking_clopenMoveColoring_on_union
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {L : Finset G} (hL : SymmetricMoves L) {k : ℕ} {Y : Set X}
    {l : List (Set X)} (hcl : ∀ U ∈ l, IsClopen U)
    (hsub : ∀ U ∈ l, U ⊆ Y) (hind : ∀ U ∈ l, MoveIndependent L U)
    (hdeg : ∀ x ∈ Y, (activeMoves L Y x).card ≤ k) :
    Nonempty (flat_HirschProof_ClopenPacking_ClopenMoveColoring L k {x | ∃ A ∈ l, x ∈ A}) := by
  induction l with
  | nil =>
    have he : {x : X | ∃ A ∈ ([] : List (Set X)), x ∈ A} = ∅ := by
      ext x
      simp
    rw [he]
    exact ⟨flat_HirschProof_ClopenPacking_ClopenMoveColoring.flat_HirschProof_ClopenPacking_empty L k⟩
  | cons V l ih =>
    let A := {x : X | ∃ U ∈ l, x ∈ U}
    obtain ⟨C⟩ := ih (fun U hu => hcl U (List.mem_cons_of_mem V hu))
      (fun U hu => hsub U (List.mem_cons_of_mem V hu))
      (fun U hu => hind U (List.mem_cons_of_mem V hu))
    have hAY : A ⊆ Y := by
      rintro x ⟨u,hu,hxu⟩
      exact hsub u (List.mem_cons_of_mem V hu) hxu
    have hdeg' (x : X) (hx : x ∈ V) :
        (activeMoves L A x).card ≤ k := by
      have hsub' : activeMoves L A x ⊆ activeMoves L Y x := by
        intro g hg
        obtain ⟨hgL,hne,hgx⟩ := mem_activeMoves.mp hg
        exact mem_activeMoves.mpr ⟨hgL,hne,hAY hgx⟩
      exact (Finset.card_le_card hsub').trans (hdeg x (hsub V List.mem_cons_self hx))
    have he : {x : X | ∃ U ∈ V::l, x ∈ U} = A ∪ V := by
      ext x
      constructor
      · rintro ⟨U,hu,hxu⟩
        rcases List.mem_cons.mp hu with rfl|hu
        · exact Or.inr hxu
        · exact Or.inl ⟨U,hu,hxu⟩
      · rintro (⟨U,hu,hxu⟩|hx)
        · exact ⟨U,List.mem_cons_of_mem V hu,hxu⟩
        · exact ⟨V,List.mem_cons_self,hx⟩
    rw [he]
    exact C.flat_HirschProof_ClopenPacking_extend hact hL (hcl V List.mem_cons_self) (hind V List.mem_cons_self) hdeg'

/-- A finite set of continuous move maps admits a clopen coloring using one more than
the maximum degree on a clopen subspace. -/
theorem exists_clopen_bounded_degree_coloring [T2Space X] [CompactSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U}) {L : Finset G} (hL : SymmetricMoves L)
    {Y : Set X} (hY : IsClopen Y) {k : ℕ}
    (hdeg : ∀ x ∈ Y, (activeMoves L Y x).card ≤ k) :
    ∃ C : Fin (k+1) → Set X, (∀ i, IsClopen (C i)) ∧ (∀ i, C i ⊆ Y) ∧
      (∀ x ∈ Y, ∃ i, x ∈ C i) ∧ ∀ i, MoveIndependent L (C i) := by
  classical
  obtain ⟨n,U,hUc,hcover,hind⟩ := exists_clopen_move_separation hact hfree hbasis L
  let V (i : Fin n) := U i ∩ Y
  let l := List.ofFn V
  have hLmem : ∀ A ∈ l, ∃ i, V i = A := fun A hA => List.mem_ofFn.mp hA
  have he : {x : X | ∃ A ∈ l, x ∈ A} = Y := by
    ext x
    constructor
    · rintro ⟨A,hA,hx⟩
      obtain ⟨i,rfl⟩ := hLmem A hA
      exact hx.2
    · intro hx
      obtain ⟨i,hi⟩ := hcover x
      exact ⟨V i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi,hx⟩
  have cc := flat_HirschProof_ClopenPacking_clopenMoveColoring_on_union hact hL
    (fun A hA => by obtain ⟨i,rfl⟩ := hLmem A hA; exact (hUc i).inter hY)
    (fun A hA x hx => by obtain ⟨i,rfl⟩ := hLmem A hA; exact hx.2)
    (fun A hA => by
      obtain ⟨i,rfl⟩ := hLmem A hA
      exact MoveIndependent.mono (hind i) Set.inter_subset_left) hdeg
  rw [he] at cc
  obtain ⟨C⟩ := cc
  exact ⟨C.color,C.clopen,C.inside,C.covers,C.independent⟩

end Coloring

section Packing

open scoped Pointwise
attribute [local instance] Classical.propDecidable

/-- Uniform control of separated configurations in a cubed finite neighborhood. -/
def UniformCubicPacking (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∀ K : Finset G, ∃ B : Finset G, K ⊆ B ∧ 1 ∈ B ∧ SymmetricMoves B ∧
    ∀ T : Finset G, T ⊆ B*B*B →
      (∀ g ∈ T, ∀ h ∈ T, g ≠ h → g*h⁻¹ ∉ B) → T.card ≤ k

universe u

/-- The separated-center construction yields finite dynamic dimension from uniform
cubic packing, with all colors clopen. -/
theorem compactClopenDADLE_of_cubicPacking {G : Type u} [Group G] {k : ℕ}
    (hp : UniformCubicPacking G k) : CompactClopenDADLE G k := by
  classical
  intro X _ _ _ _ hbasis hact hfree K hK
  obtain ⟨B,hKB,h1,hB,hpack⟩ := hp K
  obtain ⟨A,hA,hAi,hAtop⟩ := exists_clopen_separated_centers hact hfree hbasis hB h1
  let L := B*K*B
  have memL (a b c : G) (ha : a ∈ B) (hb : b ∈ K) (hc : c ∈ B) :
      a*b*c ∈ L :=
    Finset.mem_mul.mpr ⟨a*b,Finset.mem_mul.mpr ⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
  have listL {g : G} (hg : g ∈ L) : ∃ a ∈ B, ∃ b ∈ K, ∃ c ∈ B, a*b*c = g := by
    obtain ⟨d,hd,c,hc,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hd
    exact ⟨a,ha,b,hb,c,hc,rfl⟩
  have hL : SymmetricMoves L := by
    intro g hg
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := listL hg
    simpa only [mul_inv_rev,mul_assoc] using memL _ _ _ (hB hc) (hK hb) (hB ha)
  have hdeg (x : X) (_ : x ∈ A) : (activeMoves L A x).card ≤ k := by
    apply hpack
    · intro g hg
      obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := listL (mem_activeMoves.mp hg).1
      exact Finset.mem_mul.mpr ⟨a*b,Finset.mem_mul.mpr ⟨a,ha,b,hKB hb,rfl⟩,c,hc,rfl⟩
    · intro g hg h hh hne hin
      have hgA := (mem_activeMoves.mp hg).2.2
      have hhA := (mem_activeMoves.mp hh).2.2
      have hgh : g*h⁻¹ ≠ 1 := by
        intro he
        apply hne
        simpa using congrArg (fun z : G => z*h) he
      exact hAi (h • x) hhA (g*h⁻¹) hin hgh (by rwa [mul_smul,inv_smul_smul])
  obtain ⟨C,hC,_,hCcover,hCi⟩ := exists_clopen_bounded_degree_coloring hact hfree hbasis hL hA hdeg
  refine ⟨fun i => moveThickening B (C i),fun i => isClopen_moveThickening hact B (hC i),?_,
    B.card,?_⟩
  · intro x
    have hx : x ∈ moveThickening B A := hAtop.symm ▸ Set.mem_univ _
    obtain ⟨g,hg,z,hz,rfl⟩ := hx
    obtain ⟨i,hi⟩ := hCcover z hz
    exact ⟨i,g,hg,z,hi,rfl⟩
  · intro i x
    by_cases hx : x ∈ moveThickening B (C i)
    · obtain ⟨g0,hg0,a,ha,ha0⟩ := hx
      refine ⟨B.image (fun g => g • a),Finset.card_image_le,?_⟩
      intro y hy
      have hc {w : X} (p : Relation.ReflTransGen (TestEdge K (moveThickening B (C i))) x w) :
          ∃ g ∈ B, g • a = w := by
        induction p with
        | refl => exact ⟨g0,hg0,ha0⟩
        | @tail v w p e ih =>
          obtain ⟨g,hg,hgv⟩ := ih
          obtain ⟨j,hj,b,hb,hjw⟩ := e.2.1
          obtain ⟨t,ht,htw⟩ := e.2.2
          have hmove : (j⁻¹*t*g) • a = b := by
            rw [mul_smul,mul_smul,hgv,← mul_smul,mul_smul,htw,← hjw,inv_smul_smul]
          have hIdentity : j⁻¹*t*g = 1 := by
            by_contra hne
            exact hCi i a ha _ (memL _ _ _ (hB hj) ht hg) hne (hmove.symm ▸ hb)
          have hab : a = b := by simpa only [hIdentity,one_smul] using hmove
          exact ⟨j,hj,hab.symm ▸ hjw⟩
      obtain ⟨g,hg,hgy⟩ := hc hy.2
      exact Finset.mem_image.mpr ⟨g,hg,hgy⟩
    · exact ⟨∅,by simp,fun _ h => (hx h.1).elim⟩

/-- Every action of a locally finite group has the one-set finite-component bound. -/
theorem compactClopenDADLE_zero_of_locallyFinite {G : Type u} [Group G]
    (h : IsLocallyFiniteGroup G) : CompactClopenDADLE G 0 := by
  classical
  intro X _ _ _ _ _ _ _ K _
  let H := Subgroup.closure (K : Set G)
  letI : Finite H := h H ⟨K,rfl⟩
  letI := Fintype.ofFinite H
  refine ⟨fun _ => univ,fun _ => isClopen_univ,fun x => ⟨0,Set.mem_univ x⟩,
    Fintype.card H,fun i x => ?_⟩
  refine ⟨Finset.univ.image (fun g : H => (g.val : G) • x),
    Finset.card_image_le.trans (by simp),?_⟩
  intro y hy
  have reach {z : X} (p : Relation.ReflTransGen (TestEdge K univ) x z) :
      ∃ a : H, (a.val : G) • x = z := by
    induction p with
    | refl => exact ⟨1,one_smul _ _⟩
    | @tail v w p e ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨g,hg,hgw⟩ := e.2.2
      let b : H := ⟨g,Subgroup.subset_closure hg⟩
      exact ⟨b*a,by change (g*a.val) • x = w; rw [mul_smul,ha,hgw]⟩
  obtain ⟨a,ha⟩ := reach hy.2
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩

end Packing

end LocalHirschHyperfinite

end

/- Source: HirschProof.IntegerLatticePacking -/
section

set_option autoImplicit false
noncomputable section

open Set Topology TopologicalSpace
open scoped Pointwise

namespace LocalHirschHyperfinite

/-- Each finite test set is in the image of a lattice of fixed rank. -/
def HasBoundedIntegerLifts (G : Type*) [Group G] (e : ℕ) : Prop :=
  ∀ K : Finset G, ∃ f : Multiplicative (Fin e → ℤ) →* G,
    ∀ g ∈ K, g ∈ Set.range f

private def flat_HirschProof_IntegerLatticePacking_intBox (e : ℕ) (s : ℤ) : Finset (Fin e → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(s : ℤ)) s)

private theorem flat_HirschProof_IntegerLatticePacking_mem_intBox {e : ℕ} {s : ℤ} {v : Fin e → ℤ} :
    v ∈ flat_HirschProof_IntegerLatticePacking_intBox e s ↔ ∀ i, -s ≤ v i ∧ v i ≤ s := by
  simp only [flat_HirschProof_IntegerLatticePacking_intBox,Fintype.mem_piFinset,Finset.mem_Icc]

section Packing
attribute [local instance] Classical.decEq

variable {G : Type*} [Group G]

private def flat_HirschProof_IntegerLatticePacking_latticeImage {e : ℕ} (f : Multiplicative (Fin e → ℤ) →* G) (s : ℤ) : Finset G := by
  classical
  exact (flat_HirschProof_IntegerLatticePacking_intBox e s).image (fun v => f (Multiplicative.ofAdd v))

private theorem flat_HirschProof_IntegerLatticePacking_mem_latticeImage {e : ℕ} {f : Multiplicative (Fin e → ℤ) →* G} {s : ℤ} {g : G} :
    g ∈ flat_HirschProof_IntegerLatticePacking_latticeImage f s ↔ ∃ v : Fin e → ℤ, (∀ i, -s ≤ v i ∧ v i ≤ s) ∧
      f (Multiplicative.ofAdd v) = g := by
  classical
  simp only [flat_HirschProof_IntegerLatticePacking_latticeImage,Finset.mem_image,flat_HirschProof_IntegerLatticePacking_mem_intBox]

private theorem flat_HirschProof_IntegerLatticePacking_exists_latticeImage_bound {e : ℕ} {f : Multiplicative (Fin e → ℤ) →* G}
    {K : Finset G} (hK : ∀ g ∈ K, g ∈ Set.range f) :
    ∃ n : ℕ, K ⊆ flat_HirschProof_IntegerLatticePacking_latticeImage f n := by
  classical
  have hex (g : G) : ∃ v : Fin e → ℤ, g ∈ K → f (Multiplicative.ofAdd v) = g := by
    by_cases hg : g ∈ K
    · obtain ⟨v,he⟩ := hK g hg
      exact ⟨Multiplicative.toAdd v,fun _ => he⟩
    · exact ⟨0,fun h => (hg h).elim⟩
  choose v hv using hex
  let R (g : G) := (Finset.univ : Finset (Fin e)).sup (fun i => (v g i).natAbs)
  refine ⟨K.sup R, fun g hg => flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mpr ⟨v g,?_,hv g hg⟩⟩
  intro i
  have h : (v g i).natAbs ≤ K.sup R :=
    (Finset.le_sup (f := fun i => (v g i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := R) hg)
  have h' := Int.ofNat_le.mpr h
  omega

private theorem flat_HirschProof_IntegerLatticePacking_inv_mem_latticeImage {e : ℕ} (f : Multiplicative (Fin e → ℤ) →* G) (s : ℤ) :
    SymmetricMoves (flat_HirschProof_IntegerLatticePacking_latticeImage f s) := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mp hg
  refine flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mpr ⟨-v,fun i => ?_,?_⟩
  · obtain ⟨ha,hb⟩ := hv i
    change -s ≤ -(v i) ∧ -(v i) ≤ s
    omega
  · exact f.map_inv (Multiplicative.ofAdd v)

private theorem flat_HirschProof_IntegerLatticePacking_triple_latticeImage {e : ℕ} (f : Multiplicative (Fin e → ℤ) →* G) (s : ℤ) :
    flat_HirschProof_IntegerLatticePacking_latticeImage f s * flat_HirschProof_IntegerLatticePacking_latticeImage f s * flat_HirschProof_IntegerLatticePacking_latticeImage f s ⊆ flat_HirschProof_IntegerLatticePacking_latticeImage f (3*s) := by
  classical
  intro g hg
  obtain ⟨d,hd,c,hc,rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hd
  obtain ⟨v,hv,rfl⟩ := flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mp ha
  obtain ⟨w,hw,rfl⟩ := flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mp hb
  obtain ⟨q,hq,rfl⟩ := flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mp hc
  refine flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mpr ⟨v+w+q,fun i => ?_,?_⟩
  · have h₁ := hv i
    have h₂ := hw i
    have h₃ := hq i
    change -(3*s) ≤ v i + w i + q i ∧ v i + w i + q i ≤ 3*s
    omega
  · change f (Multiplicative.ofAdd v * Multiplicative.ofAdd w * Multiplicative.ofAdd q) = _
    rw [map_mul,map_mul]

private def flat_HirschProof_IntegerLatticePacking_boxCode {e : ℕ} (s : ℕ) (v : Fin e → ℤ) : Fin e → ℤ :=
  fun i => (v i + 3*(s : ℤ)) / ((s : ℤ)+1)

private theorem flat_HirschProof_IntegerLatticePacking_boxCode_mem {e s : ℕ} {v : Fin e → ℤ}
    (h : ∀ i, -(3*(s : ℤ)) ≤ v i ∧ v i ≤ 3*(s : ℤ)) (i : Fin e) :
    flat_HirschProof_IntegerLatticePacking_boxCode s v i ∈ Finset.Icc (0 : ℤ) 5 := by
  have hdiv : 0 < (s : ℤ)+1 := by omega
  have hne : 0 ≤ v i + 3*(s : ℤ) := by have := (h i).1; omega
  have hlt : v i + 3*(s : ℤ) < 6*((s : ℤ)+1) := by have := (h i).2; omega
  refine Finset.mem_Icc.mpr ⟨Int.ediv_nonneg hne (le_of_lt hdiv),?_⟩
  have h6 := (Int.ediv_lt_iff_lt_mul hdiv).mpr hlt
  change (v i + 3*(s : ℤ)) / ((s : ℤ)+1) ≤ 5
  omega

private theorem flat_HirschProof_IntegerLatticePacking_boxCode_eq_imp {e s : ℕ} {v w : Fin e → ℤ}
    (h : flat_HirschProof_IntegerLatticePacking_boxCode s v = flat_HirschProof_IntegerLatticePacking_boxCode s w) :
    ∀ i, -(s : ℤ) ≤ v i - w i ∧ v i - w i ≤ s := by
  intro i
  have hdiv : 0 < (s : ℤ)+1 := by omega
  let a := v i + 3*(s : ℤ)
  let b := w i + 3*(s : ℤ)
  let m := (s : ℤ)+1
  have hab : a/m = b/m := congrFun h i
  have ha := Int.emod_add_mul_ediv a m
  have hb := Int.emod_add_mul_ediv b m
  have hra : a % m ≤ (s : ℤ) := by
    have hz : a % m < (s : ℤ)+1 := Int.emod_lt_of_pos a hdiv
    omega
  have hrb : b % m ≤ (s : ℤ) := by
    have hz : b % m < (s : ℤ)+1 := Int.emod_lt_of_pos b hdiv
    omega
  have hma : 0 ≤ a % m := Int.emod_nonneg a hdiv.ne.symm
  have hmb : 0 ≤ b % m := Int.emod_nonneg b hdiv.ne.symm
  rw [hab] at ha
  have hdiff : v i - w i = a % m - b % m := by
    have he : a-b = a % m - b % m := by omega
    change a-b = a % m - b % m at he
    simp only [a,b] at he
    omega
  exact ⟨by linarith,by linarith⟩

/-- A fixed number of integer generators gives uniform cubic packing. The lattice
maps may have a kernel, so finite torsion in the image poses no problem. -/
theorem uniformCubicPacking_of_integerLifts (e : ℕ) (h : HasBoundedIntegerLifts G e) :
    UniformCubicPacking G (6^e) := by
  classical
  intro K
  obtain ⟨f,hf⟩ := h K
  obtain ⟨s,hs⟩ := flat_HirschProof_IntegerLatticePacking_exists_latticeImage_bound hf
  let B := flat_HirschProof_IntegerLatticePacking_latticeImage f (s : ℤ)
  refine ⟨B,hs,flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mpr ⟨0,fun i => by simp, f.map_one⟩,
    flat_HirschProof_IntegerLatticePacking_inv_mem_latticeImage f s,?_⟩
  intro T hT hSep
  have hlift (g : G) : ∃ v : Fin e → ℤ, g ∈ T →
      (∀ i, -(3*(s : ℤ)) ≤ v i ∧ v i ≤ 3*(s : ℤ)) ∧ f (Multiplicative.ofAdd v) = g := by
    by_cases hg : g ∈ T
    · obtain ⟨v,hv,he⟩ := flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mp (flat_HirschProof_IntegerLatticePacking_triple_latticeImage f s (hT hg))
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun hc => (hg hc).elim⟩
  choose v hv using hlift
  let D := Fintype.piFinset (fun _ : Fin e => Finset.Icc (0 : ℤ) 5)
  have hmap : Set.MapsTo (fun g => flat_HirschProof_IntegerLatticePacking_boxCode s (v g)) (↑T : Set G) (↑D : Set (Fin e → ℤ)) :=
    fun g hg => Fintype.mem_piFinset.mpr fun i => flat_HirschProof_IntegerLatticePacking_boxCode_mem (hv g hg).1 i
  have hinj : Set.InjOn (fun g => flat_HirschProof_IntegerLatticePacking_boxCode s (v g)) (↑T : Set G) := by
    intro g hg k hk he
    by_contra hn
    apply hSep g hg k hk hn
    refine flat_HirschProof_IntegerLatticePacking_mem_latticeImage.mpr ⟨v g-v k,flat_HirschProof_IntegerLatticePacking_boxCode_eq_imp he,?_⟩
    change f (Multiplicative.ofAdd (v g) * (Multiplicative.ofAdd (v k))⁻¹) = _
    rw [map_mul,map_inv,(hv g hg).2,(hv k hk).2]
  have hcard : D.card = 6^e := by
    simp [D,Fintype.card_piFinset]
  exact hcard ▸ Finset.card_le_card_of_injOn _ hmap hinj

end Packing

universe u

theorem compactClopenDADLE_of_integerLifts {G : Type u} [Group G]
    {e : ℕ} (h : HasBoundedIntegerLifts G e) : CompactClopenDADLE G (6^e) :=
  compactClopenDADLE_of_cubicPacking (uniformCubicPacking_of_integerLifts e h)

end LocalHirschHyperfinite

end

/- Source: MetabelianProof.QuotientDAD -/
section

set_option autoImplicit false
noncomputable section

open scoped IsMulCommutative

namespace MetabelianHyperfinite

open LocalHirschHyperfinite

private def flat_MetabelianProof_QuotientDAD_integerLift {B : Type*} [CommGroup B] {e : ℕ}
    (a : Fin e → B) : Multiplicative (Fin e → ℤ) →* B where
  toFun v := PaletteBox.eval a (Multiplicative.toAdd v)
  map_one' := PaletteBox.eval_zero a
  map_mul' _ _ := PaletteBox.eval_add _ _ _

/-- A finite generating set of an abelian group gives a surjection from an
integer lattice of finite rank. -/
theorem exists_surjective_integerLift (B : Type*) [CommGroup B] [Group.FG B] :
    ∃ e : ℕ, ∃ f : Multiplicative (Fin e → ℤ) →* B, Function.Surjective f := by
  classical
  obtain ⟨S,hS⟩ := Group.fg_def.mp (inferInstance : Group.FG B)
  let a (i : Fin S.card) : B := (layerEnum S i).val
  let f := flat_MetabelianProof_QuotientDAD_integerLift a
  have hContain : (S : Set B) ⊆ f.range := by
    intro x hx
    let i : Fin S.card := (layerEnum S).symm ⟨x,hx⟩
    refine ⟨Multiplicative.ofAdd (Pi.single i 1), ?_⟩
    change PaletteBox.eval a (Pi.single i 1) = x
    rw [PaletteBox.eval_single]
    simp [a,i]
  have hTop := (Subgroup.closure_le f.range).mpr hContain
  rw [hS] at hTop
  exact ⟨S.card,f,fun x => hTop (show x ∈ (⊤ : Subgroup B) by simp)⟩

/-- All homomorphic images of a fixed finitely generated abelian group have a
common compact clopen dynamic dimension bound. -/
theorem compactClopenDADLE_of_surjective_image (B : Type*) [CommGroup B] [Group.FG B] :
    ∃ e : ℕ, ∀ (H : Type*) [Group H] (f : B →* H), Function.Surjective f →
      CompactClopenDADLE H (6^e) := by
  obtain ⟨e,g,hg⟩ := exists_surjective_integerLift B
  refine ⟨e, fun H _ f hf => compactClopenDADLE_of_integerLifts ?_⟩
  intro K
  exact ⟨f.comp g, fun x _ => hf.comp hg x⟩

theorem QuotientStages.exists_stageDADBound {G : Type*} [Group G] {A : Subgroup G} [A.Normal]
    [IsMulCommutative (G ⧸ A)] (Q : QuotientStages G A) (n : ℕ) :
    ∃ e : ℕ, ∀ P : Subgroup (Q.stage n), CompactClopenDADLE ((Q.stage n) ⧸ P) (6^e) := by
  letI : Group.FG (Q.stage n) := (Group.fg_iff_subgroup_fg (Q.stage n)).mpr (Q.finitelyGenerated n)
  obtain ⟨e,he⟩ := compactClopenDADLE_of_surjective_image (Q.stage n)
  exact ⟨e, fun P => he _ (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)⟩

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CoverPiece -/
section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite ChartModel PaletteWord
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable {A : Subgroup G} [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]

private theorem flat_MetabelianProof_CoverPiece_bounded_horizontal_word_radius (L : ProperIntegerLength G) (r a : ℕ) :
    ∃ ℓ : ℕ, ∀ g ∈ horizontalSubgroup A L r, L.len g ≤ a → IsWord (generators A L r) ℓ g := by
  classical
  let T := (L.finite_ball a).toFinset.filter (· ∈ horizontalSubgroup A L r)
  have hWord (g : (T : Set G)) : ∃ ℓ, IsWord (generators A L r) ℓ g.val :=
    (exists_isWord_iff_mem_closure (fun {_} h => generators_inv A L r h) g.val).mpr
      (Finset.mem_filter.mp g.property).2
  choose b hb using hWord
  refine ⟨T.attach.sup b,fun g hg hlen => ?_⟩
  let gg : (T : Set G) := ⟨g,Finset.mem_filter.mpr ⟨(L.finite_ball a).mem_toFinset.mpr hlen,hg⟩⟩
  exact word_mono (fun _ h => h) (Finset.le_sup (f := b) (Finset.mem_attach T gg)) (hb gg)

private theorem flat_MetabelianProof_CoverPiece_controlled_quotient_image (Q : QuotientStages G A) (n : ℕ)
    (P : Subgroup (G ⧸ A)) (C : Set G) (hC : Controlled A (Q.ambient n) C)
    (π : G → Q.StageQuotient n P)
    (hπ : ∀ g (hg : g ∈ Q.ambient n), π g = Q.stageQuotientProjection n P ⟨g,hg⟩) :
    (π '' C).Finite := by
  obtain ⟨D,hDA,_,F,hF,hFH,hCF⟩ := hC
  apply (hF.image π).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := hCF hg
  have huH := Q.kernel_le_ambient n (hDA hu)
  refine ⟨v,hv,?_⟩
  rw [hπ v (hFH hv), hπ (u*v) ((Q.ambient n).mul_mem huH (hFH hv))]
  have hU : Q.stageProjection n ⟨u,huH⟩ = 1 := Subtype.ext ((QuotientGroup.eq_one_iff _).mpr (hDA hu))
  have he : (⟨u*v,(Q.ambient n).mul_mem huH (hFH hv)⟩ : Q.ambient n) = ⟨u,huH⟩ * ⟨v,hFH hv⟩ := rfl
  have hU' : Q.stageQuotientProjection n P ⟨u,huH⟩ = 1 := by
    change QuotientGroup.mk' (Q.stageStabilizer n P) (Q.stageProjection n ⟨u,huH⟩) = 1
    rw [hU,map_one]
  rw [he,map_mul,hU',one_mul]

/-- The chart plan, its horizontal subgroup and both family counts are chosen
on the fixed stabilizer stratum before any test or length bound is available. -/
theorem exists_stagePieceCover (cut : HasAbelianCut G X A)
    (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m)
    (P : {P : Subgroup (G ⧸ A) // P ≤ Q.stage n}) (C W : Set G)
    (hC : Controlled A (Q.ambient n) C) (hW : Controlled A (Q.ambient n) W)
    (hC₁ : 1 ∈ C) (hCinv : ∀ g ∈ C, g⁻¹ ∈ C) (d : ℕ)
    (hDAD : CompactClopenDADLE (Q.StageQuotient n P.val) d) :
    ∃ C' : Set G, Controlled A (Q.ambient n) C' ∧
      ∃ k : ℕ, 1 ≤ k ∧ StagePieceCover (X := X) Q L n m P C W C' d k := by
  classical
  let Γ := Q.StageQuotient n P.val
  letI : CommGroup Γ := inferInstanceAs (CommGroup (Q.StageQuotient n P.val))
  letI : Countable (G ⧸ A) := (QuotientGroup.mk'_surjective A).countable
  letI : Countable Γ := (QuotientGroup.mk'_surjective (Q.stageStabilizer n P.val)).countable
  letI : MeasurableSpace Γ := ⊤
  letI : DiscreteMeasurableSpace Γ := ⟨fun _ => trivial⟩
  let φ := Q.stageQuotientProjection n P.val
  let π (g : G) : Γ := if hg : g ∈ Q.ambient n then φ ⟨g,hg⟩ else 1
  have hπ (g : G) (hg : g ∈ Q.ambient n) : π g = φ ⟨g,hg⟩ := dif_pos hg
  have hCH := hC.subset_ambient (Q.kernel_le_ambient n)
  have hπinv (g : G) (hg : g ∈ C) : π g⁻¹ = (π g)⁻¹ := by
    rw [hπ _ ((Q.ambient n).inv_mem (hCH hg)),hπ _ (hCH hg)]
    exact map_inv φ ⟨g,hCH hg⟩
  have hπ₁ : π 1 = 1 := (hπ 1 (Q.ambient n).one_mem).trans (map_one φ)
  let K := (flat_MetabelianProof_CoverPiece_controlled_quotient_image Q n P.val C hC π hπ).toFinset
  have hK₀ (v : Γ) : v ∈ K ↔ v ∈ π '' C := Set.Finite.mem_toFinset _
  have hK₁ : (1 : Γ) ∈ K := (hK₀ 1).mpr ⟨1,hC₁,hπ₁⟩
  have hKinv : SymmetricMoves K := by
    intro v hv
    obtain ⟨g,hg,rfl⟩ := (hK₀ v).mp hv
    exact (hK₀ _).mpr ⟨g⁻¹,hCinv g hg,hπinv g hg⟩
  obtain ⟨rule⟩ := exists_rules (fun _ : Layer Γ => 0) K hKinv hK₁ d hDAD
  obtain ⟨comp⟩ := Q.exists_stageComparisons (X := X) L n P.val P.property C W hC hW rule.chartMoves
  let σ (v : Γ) : G := (comp.lift v).val
  obtain ⟨plan⟩ := ChartModel.Rules.exists_horizontalPlan A rule L σ comp.slope (X := X)
  let V := ball rule.chartMoves plan.R
  have hV : V.Nonempty := ⟨1,(mem_ball _ _ _).mpr (word_one _ _)⟩
  let r := comp.slope*(plan.R+1)
  let H := horizontalSubgroup A L r
  let B := generators A L r
  let hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B := fun {_} h => generators_inv A L r h
  let C' := chartLabels V σ (H : Set G)
  have hσ (v : Γ) : σ v ∈ Q.ambient n := (comp.lift v).property
  have hH : Controlled A (Q.ambient n) (H : Set G) := by
    refine ⟨H,horizontalSubgroup_le L r,horizontalSubgroup_fg L r,{1},finite_singleton _,?_,?_⟩
    · exact singleton_subset_iff.mpr (Q.ambient n).one_mem
    · intro g hg
      exact ⟨g,hg,1,Set.mem_singleton 1,mul_one g⟩
  refine ⟨C',controlled_chartLabels V σ (fun v _ => hσ v) hH,
    2 ^ abelianRank H,Nat.one_le_pow _ _ (by decide),?_⟩
  intro a₀ F S₀ U Pm hFi hSi _ hS₁ hFC hS hU hIn
  obtain ⟨a,ha⟩ := flat_MetabelianProof_CoverPiece_bounded_horizontal_word_radius (A := A) L r (comp.lengthBound plan.R a₀)
  have hStep {x : X} {v : Γ} {g : G} (hx : x ∈ U) (hv : v ∈ V)
      (hv' : v*(π g)⁻¹ ∈ V) (hg : g ∈ F) :
      (wordNear B hB).near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)) := by
    have hgH := hCH (hFC g hg).1
    rw [hπ g hgH] at hv' ⊢
    obtain ⟨y,hy,hyL,hyEq⟩ := comp.first plan.R a₀ x (hIn x hx).1 (hIn x hx).2.2.2
      ⟨g,hgH⟩ (hFC g hg).1 (hFC g hg).2 v ((mem_ball _ _ _).mp hv) ((mem_ball _ _ _).mp hv')
    exact wordNear_near_iff.mpr ⟨y,ha y hy hyL,hyEq⟩
  have hSecond (x : X) (hx : x ∈ U) (u : Γ) (hu : u ∈ rule.chartMoves) (v : Γ)
      (hv : v ∈ V) (huv : u*v ∈ V) : (wordNear B hB).near a (σ u • (σ v • x)) (σ (u*v) • x) := by
    obtain ⟨y,hy,hyL,hyEq⟩ := comp.second plan.R a₀ x (hIn x hx).1 (hIn x hx).2.2.2
      u v (word_mono (fun _ h => h) (Nat.le_trans (by decide) plan.Rlarge) (isWord_single hu))
      ((mem_ball _ _ _).mp hv) ((mem_ball _ _ _).mp huv)
    exact wordNear_near_iff.mpr ⟨y,ha y hy hyL,hyEq⟩
  let Y := slotImage U V σ
  let S := (stackedTestLabels_finite V σ S₀.finite_toSet).toFinset
  have hY (y : X) (hy : y ∈ Y) : Q.projectedStabilizer m y = Pm := by
    obtain ⟨x,hx,v,_,rfl⟩ := hy
    exact (Q.projectedStabilizer_smul' m x (σ v)).trans (hIn x hx).2.1
  have hYlen (y : X) (hy : y ∈ Y) :
      Q.stabilizerHeight L m y ≤ a₀ + 2*V.sup (L.len ∘ σ) := by
    obtain ⟨x,hx,v,hv,rfl⟩ := hy
    have hLen : L.len (σ v) ≤ V.sup (L.len ∘ σ) := Finset.le_sup (f := L.len ∘ σ) hv
    exact (Q.stabilizerHeight_regular L m x (σ v)).trans <| Nat.add_le_add
      ((Q.stabilizerHeight_le_height L (hn.trans hnm) le_rfl x).trans (hIn x hx).2.2.1)
      (Nat.mul_le_mul_left _ hLen)
  obtain ⟨L₀,hL₀,hRepair⟩ := Q.exists_finite_repair L m Pm S Y _ hY hYlen
  obtain ⟨aux,Z,b,hAux,hSurv,hBound⟩ := cover_cut Q cut L m Pm H
    (horizontalSubgroup_fg L r) (horizontalSubgroup_le L r) B hB
    (fun g hg => Subgroup.subset_closure hg) a U hU V hV σ
    (fun v _ => Q.ambient_mono hnm (hσ v)) S₀ hS₁ hSi hS (fun x hx => (hIn x hx).2.1)
    L₀ (fun _ hg => hL₀ hg) (fun s hs t ht hp => hRepair s ((Set.Finite.mem_toFinset _).mpr hs)
      t ((Set.Finite.mem_toFinset _).mpr ht) hp)
  let U₀ := U \ (⋃ j, (aux j).support)
  have hU₀ : MeasurableSet U₀ := hU.diff (MeasurableSet.iUnion fun j => (aux j).measurable_support)
  have hMaps : MapsTo (CoverSlots.associated σ) (CoverSlots.domain U₀ V) Z := by
    intro x hx
    exact hSurv x.1 hx.1.1 (fun i hi => hx.1.2 (mem_iUnion.mpr ⟨i,hi⟩)) x.2 hx.2
  have hDistinct (x : X) (hx : x ∈ U₀) (u : Γ) (_hu : u ∈ rule.chartMoves) (hu₁ : u ≠ 1)
      (v : Γ) (_hv : v ∈ V) : ¬ moveRel (A : Set G) (σ v • x) (σ u • (σ v • x)) := by
    exact comp.orbit_separated x (hIn x hx.1).1 u v hu₁
  obtain ⟨first,hFirst,hCov⟩ := exists_planned_firstCells A L (Q.height L m) U₀ hU₀ σ F π hFi
    (fun g hg => hπinv g (hFC g hg).1) rule hK₁
    (fun g hg => (hK₀ _).mpr ⟨g,(hFC g hg).1,rfl⟩) comp.slope plan Z a b hMaps
    (fun {_ _ _} hx _ hv hv' hg => hStep hx.1 hv hv' hg) hBound (fun x hx => hSecond x hx.1) hDistinct
  refine ⟨first,aux,fun i => ⟨(hFirst i).1.trans diff_subset,(hFirst i).2⟩,hAux,?_⟩
  intro x hx
  by_cases h : x ∈ ⋃ i, (aux i).support
  · exact Or.inr (mem_iUnion.mp h)
  · exact Or.inl (hCov x ⟨hx,h⟩)

end MetabelianHyperfinite

end

/- Source: MetabelianProof.CutCubes -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

/-- A half-open integral cube enlarged in each direction. -/
def InCube {I : Type*} (side margin : ℕ) (c q : I → ℤ) : Prop :=
  ∀ i, (side : ℤ) * c i - (margin : ℤ) ≤ q i ∧
    q i < (side : ℤ) * (c i + 1) + (margin : ℤ)

/-- Pointwise distance in the maximum norm. This definition includes the empty
coordinate set without needing a separate convention for its maximum. -/
def Close {I : Type*} (r : ℕ) (x y : I → ℤ) : Prop :=
  ∀ i, |x i - y i| ≤ (r : ℤ)

/-- The cube coordinate at a positive mesh size. -/
def cubeOf {I : Type*} (side : ℕ) (q : I → ℤ) : I → ℤ :=
  fun i => q i / (side : ℤ)

/-- Two cubes have the same parity when their coordinate indices agree modulo two. -/
def SameParity {I : Type*} (c c' : I → ℤ) : Prop :=
  ∀ i, c i % 2 = c' i % 2

theorem inCube_cubeOf {I : Type*} {p : ℕ} (hp : 0 < p) (q : I → ℤ) :
    InCube p 0 (cubeOf p q) q := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  intro i
  have hmod := Int.emod_nonneg (q i) (ne_of_gt hp')
  have hlt := Int.emod_lt_of_pos (q i) hp'
  have he := Int.emod_add_mul_ediv (q i) (p : ℤ)
  change p * (q i / p) - 0 ≤ q i ∧ q i < p * (q i / p + 1) + 0
  rw [mul_add, mul_one]
  constructor <;> omega

theorem close_symm {I : Type*} {r : ℕ} {x y : I → ℤ} (h : Close r x y) :
    Close r y x := by
  intro i
  rw [abs_sub_comm]
  exact h i

theorem inCube_enlarge {I : Type*} {p e r : ℕ} {c x y : I → ℤ}
    (hx : InCube p e c x) (hxy : Close r x y) :
    InCube p (e + r) c y := by
  intro i
  have h := abs_le.mp (hxy i)
  have hc := hx i
  push_cast
  constructor <;> omega

theorem close_of_sameCube {I : Type*} {p e : ℕ} {c x y : I → ℤ}
    (hx : InCube p e c x) (hy : InCube p e c y) :
    Close (p + 2 * e) x y := by
  intro i
  have hx' := hx i
  have hy' := hy i
  apply abs_le.mpr
  push_cast
  rw [mul_add, mul_one] at hx' hy'
  constructor <;> omega

private theorem flat_MetabelianProof_CutCubes_impossible_inCube_gap {p e r : ℕ} {c c' x y : ℤ}
    (hr : 2 * e + r < p)
    (hgap : c + 2 ≤ c')
    (hx : x < (p : ℤ) * (c + 1) + (e : ℤ))
    (hy : (p : ℤ) * c' - (e : ℤ) ≤ y)
    (hxy : |x - y| ≤ (r : ℤ)) : False := by
  have h := mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg p)
  have hr' : (2 : ℤ) * e + r < p := by exact_mod_cast hr
  have hh := (abs_le.mp hxy).1
  rw [mul_add, mul_one] at hx
  rw [mul_add] at h
  omega

/-- Points in distinct enlarged cubes of one parity are farther apart than
the margin between the cubes. -/
theorem cube_eq_of_close_of_sameParity {I : Type*} {p e r : ℕ} {c c' x y : I → ℤ}
    (hMargin : 2 * e + r < p) (hx : InCube p e c x) (hy : InCube p e c' y)
    (hParity : SameParity c c') (hxy : Close r x y) : c = c' := by
  funext i
  by_contra hNe
  have hi := hParity i
  rcases lt_or_gt_of_ne hNe with hlt | hgt
  · exact flat_MetabelianProof_CutCubes_impossible_inCube_gap hMargin (by omega) (hx i).2 (hy i).1 (hxy i)
  · exact flat_MetabelianProof_CutCubes_impossible_inCube_gap hMargin (by omega) (hy i).2 (hx i).1 ((close_symm hxy) i)

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutPaths -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

/-- Enlarge a patch by the old components that meet its one-step neighborhood. -/
def absorb (a : ℕ) (old patch : Set X) : Set X :=
  patch ∪ D.saturate a old (D.thicken patch a)

theorem subset_absorb (a : ℕ) (old patch : Set X) :
    patch ⊆ D.absorb a old patch :=
  subset_union_left

theorem measurableSet_absorb {a : ℕ} {old patch : Set X}
    (ho : MeasurableSet old) (hp : MeasurableSet patch) :
    MeasurableSet (D.absorb a old patch) :=
  hp.union (D.measurableSet_saturate ho (D.measurableSet_thicken hp _) _)

theorem absorb_subset_thicken {a B : ℕ} {old patch : Set X}
    (hB : D.boundComp old a B) :
    D.absorb a old patch ⊆ D.thicken patch (B + a) := by
  rintro x (hx | ⟨y, ⟨z, hz, hyz⟩, hxy⟩)
  · exact ⟨x, hx, D.refl _ _⟩
  · exact ⟨z, hz, D.triangle (hB hxy) hyz⟩

theorem thicken_absorb_subset_thicken {a B : ℕ} {old patch : Set X}
    (hB : D.boundComp old a B) :
    D.thicken (D.absorb a old patch) a ⊆ D.thicken patch (B + 2 * a) := by
  have h := (D.thicken_mono_set (D.absorb_subset_thicken (patch := patch) hB) a).trans
    (D.thicken_thicken patch (B + a) a)
  exact h.trans (D.thicken_mono_radius patch (by omega))

/-- The exterior boundary of an enlarged patch avoids every old cell. -/
theorem disjoint_old_exterior {a : ℕ} {old patch : Set X} :
    Disjoint old (D.thicken (D.absorb a old patch) a \ D.absorb a old patch) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨⟨y, hy, hxy⟩, hxa⟩
  apply hxa
  refine Or.inr ?_
  rcases hy with hy | ⟨z, hz, hyz⟩
  · exact ⟨x, ⟨y, hy, hxy⟩, D.comp_refl hx⟩
  · exact ⟨z, hz, D.comp_trans (D.comp_single hx (D.comp_start hyz) hxy) hyz⟩

private theorem flat_MetabelianProof_CutPaths_near_after_last_visit {a B : ℕ} {old : Set X} {v y : X}
    (hBound : D.boundComp old a B)
    (hPast : y = v ∨ ∃ w ∈ old, D.near a v w ∧ D.comp a old w y) :
    D.near (a + B) v y := by
  rcases hPast with rfl | ⟨w, _, hvw, hwy⟩
  · exact D.refl _ _
  · exact D.triangle hvw (hBound hwy)

/-- Collapsing consecutive visits to the old set gives a path in the added
set at the larger radius. The initial and final old stretches are retained. -/
theorem comp_union_decompose {a B : ℕ} {old added : Set X}
    (hBound : D.boundComp old a B) {x y : X}
    (h : D.comp a (old ∪ added) x y) :
    D.comp a old x y ∨
      ∃ u v : X, D.near (a + B) x u ∧ D.comp (a + B + a) added u v ∧
        (y = v ∨ ∃ w ∈ old, D.near a v w ∧ D.comp a old w y) := by
  rcases h with ⟨hx, h⟩
  induction h with
  | refl =>
      rcases hx with hx | hx
      · exact Or.inl (D.comp_refl hx)
      · exact Or.inr ⟨x, x, D.refl _ _, D.comp_refl hx, Or.inl rfl⟩
  | @tail y z _ hyz ih =>
      rcases ih with hOld | ⟨u, v, hxu, huv, hy⟩
      · rcases hyz.2.1 with hz | hz
        · exact Or.inl <| D.comp_trans hOld (D.comp_single (D.comp_end hOld) hz hyz.2.2)
        · have hxz := D.triangle (hBound hOld) hyz.2.2
          rw [Nat.add_comm B a] at hxz
          exact Or.inr ⟨z, z, hxz, D.comp_refl hz, Or.inl rfl⟩
      · by_cases hz : z ∈ added
        · have hvz := D.triangle (D.flat_MetabelianProof_CutPaths_near_after_last_visit hBound hy) hyz.2.2
          exact Or.inr ⟨u, z, hxu, D.comp_trans huv
            (D.comp_single (D.comp_end huv) hz hvz), Or.inl rfl⟩
        · have hz' : z ∈ old := hyz.2.1.resolve_right hz
          refine Or.inr ⟨u, v, hxu, huv, Or.inr ?_⟩
          rcases hy with rfl | ⟨w, hw, hvw, hwy⟩
          · exact ⟨z, hz', hyz.2.2, D.comp_refl hz'⟩
          · exact ⟨w, hw, hvw, D.comp_trans hwy
              (D.comp_single (D.comp_end hwy) hz' hyz.2.2)⟩

theorem boundComp_union_of_added {a B C : ℕ} {old added : Set X}
    (hOld : D.boundComp old a B)
    (hAdded : D.boundComp added (a + B + a) C) :
    D.boundComp (old ∪ added) a (max B (C + 2 * (a + B))) := by
  intro x y hxy
  rcases D.comp_union_decompose hOld hxy with h | ⟨u, v, hxu, huv, hvy⟩
  · exact D.mono (le_max_left _ _) (hOld h)
  · have hh := D.triangle (D.triangle hxu (hAdded huv)) (D.flat_MetabelianProof_CutPaths_near_after_last_visit hOld hvy)
    exact D.mono (by omega) hh

/-- A path that starts in an enlarged patch stays there if the exterior
boundary is removed and each internal component fits in the inner patch. -/
theorem comp_residual_stays_in_patch (P : BorelNear X)
    {a N C : ℕ} {z : X} {A Y residual : Set X}
    (hResidual : residual ⊆ Y)
    (hAvoid : Disjoint residual ((D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y)))
    (hSmall : C + a ≤ N)
    (hCompare : ∀ ⦃x y⦄, D.near (C + a) x y → P.near (C + a) x y)
    (hBound : D.boundComp (A ∩ P.ball z (2 * N)) a C)
    {x y : X} (hxA : x ∈ A) (hxBall : x ∈ P.ball z N)
    (hPath : D.comp a residual x y) :
    D.comp a (A ∩ P.ball z (2 * N)) x y := by
  rcases hPath with ⟨_, h⟩
  induction h with
  | refl => exact D.comp_refl ⟨hxA, P.mono (by omega) hxBall⟩
  | @tail v w _ hvw ih =>
      have hDist := D.triangle (hBound ih) hvw.2.2
      have hPatch : w ∈ P.ball z (2 * N) :=
        P.mono (by omega) (P.triangle hxBall (hCompare hDist))
      have hwA : w ∈ A := by
        by_contra hNot
        have hwB : w ∈ (D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y) :=
          ⟨⟨⟨v, (D.comp_end ih).1, D.symm _ hvw.2.2⟩, hNot⟩,
            hPatch, hResidual hvw.2.1⟩
        exact Set.disjoint_left.mp hAvoid hvw.2.1 hwB
      exact D.comp_trans ih (D.comp_single (D.comp_end ih) ⟨hwA, hPatch⟩ hvw.2.2)

end LocalHirschHyperfinite.BorelNear

end

/- Source: MetabelianProof.CutLabels -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

private def flat_MetabelianProof_CutLabels_labelGraph {I : Type*} (c : X → I) (U : Set X) (r : ℕ) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x ∈ U, ∃ y ∈ U, c x = i ∧ c y = j ∧ D.near r x y
  symm := ⟨by
    rintro i j ⟨hne, x, hx, y, hy, hix, hjy, hxy⟩
    exact ⟨hne.symm, y, hy, x, hx, hjy, hix, D.symm _ hxy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem flat_MetabelianProof_CutLabels_walk_labelGraph {I : Type*} (c : X → I) {U : Set X}
    {r : ℕ} {x y : X} (h : D.comp r U x y) :
    Nonempty ((D.flat_MetabelianProof_CutLabels_labelGraph c U r).Walk (c x) (c y)) := by
  rcases h with ⟨_, h⟩
  induction h with
  | refl => exact ⟨.nil⟩
  | @tail a b _ e ih =>
      by_cases hEq : c a = c b
      · simpa only [hEq] using ih
      · obtain ⟨w⟩ := ih
        exact ⟨w.concat ⟨hEq, a, e.1, b, e.2.1, rfl, rfl, e.2.2⟩⟩

private theorem flat_MetabelianProof_CutLabels_near_of_labelWalk {I : Type*} {c : X → I} {U : Set X} {r C : ℕ}
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near C x y)
    {i j : I} (w : (D.flat_MetabelianProof_CutLabels_labelGraph c U r).Walk i j) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (hxi : c x = i) (hyj : c y = j) :
    D.near ((C + r) * w.length + C) x y := by
  induction w generalizing x with
  | nil => simpa using hClose hx hy (hxi.trans hyj.symm)
  | @cons i j k e w ih =>
      obtain ⟨_, a, ha, b, hb, hai, hbj, hab⟩ := e
      have hxa := hClose hx ha (hxi.trans hai.symm)
      have hby := ih hb hbj hyj
      have hxy := D.triangle (D.triangle hxa hab) hby
      change D.near ((C + r) * (w.length + 1) + C) x y
      rw [Nat.mul_succ]
      convert hxy using 1 <;> omega

/-- Measure the diameter of a component by walking only through the finite
set of labels. Each visit to one label costs at most its diameter. -/
theorem boundComp_of_label_diameters {I : Type*} [Fintype I]
    (c : X → I) {U : Set X} {r C : ℕ}
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near C x y) :
    D.boundComp U r (Fintype.card I * (C + r)) := by
  classical
  intro x y hxy
  obtain ⟨w⟩ := D.flat_MetabelianProof_CutLabels_walk_labelGraph c hxy
  have hLen : w.bypass.length + 1 ≤ Fintype.card I :=
    w.bypass_isPath.length_lt
  have hnear := D.flat_MetabelianProof_CutLabels_near_of_labelWalk hClose w.bypass (D.comp_start hxy) (D.comp_end hxy) rfl rfl
  apply D.mono _ hnear
  calc
    (C + r) * w.bypass.length + C ≤ (C + r) * w.bypass.length + (C + r) := by omega
    _ = (C + r) * (w.bypass.length + 1) := (Nat.mul_succ ..).symm
    _ ≤ (C + r) * Fintype.card I := Nat.mul_le_mul_left _ hLen
    _ = Fintype.card I * (C + r) := Nat.mul_comm ..

/-- If same-label distances are small whenever the points are within
a threshold, a path cannot first escape the diameter bound. -/
theorem boundComp_of_local_label_diameters {I : Type*} [Fintype I]
    (c : X → I) {U : Set X} {r C N : ℕ}
    (hN : 2 * (Fintype.card I * (C + r) + r) ≤ N)
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near N x y → D.near C x y) :
    D.boundComp U r (Fintype.card I * (C + r)) := by
  intro x y h
  let K := Fintype.card I * (C + r)
  let V := U ∩ D.ball x (K + r)
  have hBound : D.boundComp V r K := by
    apply D.boundComp_of_label_diameters c
    intro a b ha hb heq
    exact hClose ha.1 hb.1 heq <| D.mono (by omega)
      (D.triangle (D.symm _ ha.2) hb.2)
  have hV : D.comp r V x y := by
    rcases h with ⟨hx, h⟩
    induction h with
    | refl => exact D.comp_refl ⟨hx, D.refl _ _⟩
    | @tail a b _ e ih =>
        have hb : b ∈ V := ⟨e.2.1, D.triangle (hBound ih) e.2.2⟩
        exact D.comp_trans ih (D.comp_single (D.comp_end ih) hb e.2.2)
  exact hBound hV

end LocalHirschHyperfinite.BorelNear

end

/- Source: MetabelianProof.CutRoundLabels -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

variable {I J : Type*} [Fintype J] [Nonempty J]

/-- A point is in a translated cell if some label sends it into a cell. -/
def translatedSupport (C : I → Set X) (act : J → X → X) : Set X :=
  {x | ∃ i j, act j x ∈ C i}

/-- If nearby points in the translated support always point to the same
cell, the labels alone control the diameter of every component. -/
theorem boundComp_translatedSupport {C : I → Set X} {act : J → X → X}
    {R N B : ℕ}
    (hN : 2 * (Fintype.card J * (B + R) + R) ≤ N)
    (hSep : ∀ ⦃x y i i' j j'⦄,
      act j x ∈ C i → act j' y ∈ C i' → D.near R x y → i = i')
    (hLocal : ∀ ⦃x y i j⦄,
      act j x ∈ C i → act j y ∈ C i → D.near N x y → D.near B x y) :
    D.boundComp (translatedSupport C act) R (Fintype.card J * (B + R)) := by
  classical
  let A := translatedSupport C act
  have hExists (x : A) : ∃ ij : I × J, act ij.2 (x : X) ∈ C ij.1 := by
    obtain ⟨i, j, hij⟩ := x.property
    exact ⟨(i, j), hij⟩
  let code (x : A) := (hExists x).choose
  have hCode (x : A) : act (code x).2 (x : X) ∈ C (code x).1 := (hExists x).choose_spec
  let label (x : X) : J := if hx : x ∈ A then (code ⟨x, hx⟩).2 else Classical.choice (inferInstance : Nonempty J)
  have hLabel (x : A) : label (x : X) = (code x).2 := by
    simp only [label, dif_pos x.property, Subtype.coe_eta]
  intro x y hxy
  have hx := D.comp_start hxy
  let i := (code ⟨x, hx⟩).1
  let U : Set X := {w | ∃ hw : w ∈ A, (code ⟨w, hw⟩).1 = i}
  have hSame : D.comp R U x y := by
    rcases hxy with ⟨_, hh⟩
    induction hh with
    | refl => exact D.comp_refl ⟨hx, rfl⟩
    | @tail a b _ e ih =>
        obtain ⟨ha, hei⟩ := D.comp_end ih
        have h := hSep (hCode ⟨a, ha⟩) (hCode ⟨b, e.2.1⟩) e.2.2
        exact D.comp_trans ih (D.comp_single (D.comp_end ih) ⟨e.2.1, h.symm.trans hei⟩ e.2.2)
  refine D.boundComp_of_local_label_diameters label hN ?_ hSame
  rintro a b ⟨ha, hea⟩ ⟨hb, heb⟩ heq hab
  have hLab : (code ⟨a, ha⟩).2 = (code ⟨b, hb⟩).2 :=
    (hLabel ⟨a, ha⟩).symm.trans (heq.trans (hLabel ⟨b, hb⟩))
  have hca : act (code ⟨a, ha⟩).2 a ∈ C i := by
    rw [← hea]
    exact hCode ⟨a, ha⟩
  have hcb : act (code ⟨a, ha⟩).2 b ∈ C i := by
    rw [hLab, ← heb]
    exact hCode ⟨b, hb⟩
  exact hLocal hca hcb hab

end LocalHirschHyperfinite.BorelNear

end

/- Source: MetabelianProof.CutRound -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {X I : Type*} [MeasurableSpace X]

/-- The part of a coordinate cube in the chart of a center. -/
def patch (P : BorelNear X) (N p : ℕ) (coord : X → X → I → ℤ) (z : X) (c : I → ℤ) :
    Set X :=
  P.ball z (4 * N) ∩ {x | InCube p 0 c (coord z x)}

/-- The exterior wall of the enlarged patch, cut off in the central ball. -/
def wall (D P : BorelNear X) (a N p : ℕ) (old Y : Set X)
    (coord : X → X → I → ℤ) (z : X) (c : I → ℤ) : Set X :=
  let A := D.absorb a old (patch P N p coord z c)
  (D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y)

theorem wall_subset_patchBall {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z x : X} {c : I → ℤ}
    (h : x ∈ wall D P a N p old Y coord z c) : x ∈ P.ball z (2 * N) :=
  h.2.1

theorem wall_subset_domain {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z x : X} {c : I → ℤ}
    (h : x ∈ wall D P a N p old Y coord z c) : x ∈ Y :=
  h.2.2

theorem wall_avoids_old {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z : X} {c : I → ℤ} :
    Disjoint old (wall D P a N p old Y coord z c) :=
  (D.disjoint_old_exterior).mono_right inter_subset_left

theorem near_of_two_wall_points {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z x y : X} {c : I → ℤ}
    (hx : x ∈ wall D P a N p old Y coord z c)
    (hy : y ∈ wall D P a N p old Y coord z c) : P.near (4 * N) x y :=
  P.mono (by omega) (P.triangle (P.symm _ hx.2.1) hy.2.1)

theorem inCube_of_enlargedPatch {D P : BorelNear X} {a N p B E : ℕ}
    {old : Set X} {coord : X → X → I → ℤ} {z x : X} {c : I → ℤ}
    (hOld : D.boundComp old a B)
    (hMove : ∀ ⦃u v⦄, u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hx : x ∈ D.thicken (D.absorb a old (patch P N p coord z c)) a)
    (hxBall : x ∈ P.ball z (2 * N)) :
    InCube p E c (coord z x) := by
  obtain ⟨y, hy, hxy⟩ := D.thicken_absorb_subset_thicken hOld hx
  have h := hMove hy.1 (P.mono (by omega) hxBall) (D.symm _ hxy)
  simpa only [Nat.zero_add] using inCube_enlarge hy.2 h

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The cells of a fixed color and parity in one processing step. -/
abbrev WallIndex (Z : Set X) (par : I → ℤ) :=
  Z × {c : I → ℤ // SameParity par c}

theorem one_step {D P : BorelNear X} {a N p B E E' C : ℕ}
    {old Y Z : Set X} {coord : X → X → I → ℤ} {par : I → ℤ}
    {act : J → X → X}
    (hOld : D.boundComp old a B)
    (hSmall : 2 * (Fintype.card J * (C + (B + 2 * a)) + (B + 2 * a)) ≤ N)
    (hMargin : 2 * E + E' < p)
    (hMove : ∀ ⦃z u v⦄, z ∈ Z → u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hCross : ∀ ⦃s t x y z z'⦄, z ∈ Z → z' ∈ Z →
      act s x ∈ P.ball z (2 * N) → act t y ∈ P.ball z' (2 * N) →
      act s x ∈ Y → act t y ∈ Y → D.near (B + 2 * a) x y →
      z = z' ∧ Close E' (coord z (act s x)) (coord z' (act t y)))
    (hLocal : ∀ ⦃s x y z⦄, z ∈ Z →
      act s x ∈ P.ball z (2 * N) → act s y ∈ P.ball z (2 * N) →
      Close (p + 2 * E) (coord z (act s x)) (coord z (act s y)) →
      D.near N x y → D.near C x y) :
    let U : WallIndex Z par → Set X :=
      fun i => wall D P a N p old Y coord i.1 i.2
    (∀ ⦃s t x y i i'⦄, act s x ∈ U i → act t y ∈ U i' →
        D.near (B + 2 * a) x y → i = i') ∧
    D.boundComp (old ∪ BorelNear.translatedSupport U act) a
      (max B (Fintype.card J * (C + (B + 2 * a)) + 2 * (a + B))) := by
  let U : WallIndex Z par → Set X := fun i => wall D P a N p old Y coord i.1 i.2
  have hEnlarge (s : J) (x : X) (i : WallIndex Z par) (h : act s x ∈ U i) :
      InCube p E i.2 (coord i.1 (act s x)) :=
    inCube_of_enlargedPatch (P := P) (N := N) hOld
      (fun _ _ => hMove i.1.property) h.1.1 h.2.1
  have hSep : ∀ ⦃x y i i' s t⦄, act s x ∈ U i → act t y ∈ U i' →
      D.near (B + 2 * a) x y → i = i' := by
    rintro x y ⟨⟨z, hz⟩, ⟨c, hc⟩⟩ ⟨⟨z', hz'⟩, ⟨c', hc'⟩⟩ s t hx hy hxy
    obtain ⟨he, hclose⟩ := hCross hz hz' hx.2.1 hy.2.1 hx.2.2 hy.2.2 hxy
    subst z'
    have hPar : SameParity c c' := fun i => (hc i).symm.trans (hc' i)
    have hcEq : c = c' := cube_eq_of_close_of_sameParity hMargin
      (hEnlarge s x _ hx) (hEnlarge t y _ hy) hPar hclose
    subst c'
    rfl
  have hLocal' : ∀ ⦃x y i s⦄, act s x ∈ U i → act s y ∈ U i →
      D.near N x y → D.near C x y := by
    intro x y i s hx hy hxy
    exact hLocal i.1.property hx.2.1 hy.2.1
      (close_of_sameCube (hEnlarge s x i hx) (hEnlarge s y i hy)) hxy
  have hAdded := D.boundComp_translatedSupport hSmall hSep hLocal'
  exact ⟨fun _ _ _ _ _ _ hx hy hxy => hSep hx hy hxy, D.boundComp_union_of_added hOld
    (D.boundComp_mono subset_rfl (by omega) le_rfl hAdded)⟩

theorem bound_residual_at_center {D P : BorelNear X} {a N p B E C : ℕ}
    {old Y residual : Set X} {coord : X → X → I → ℤ} {z x y : X} {c : I → ℤ}
    (hOld : D.boundComp old a B) (hp : 0 < p) (hSmall : C + a ≤ N)
    (hCompare : ∀ ⦃u v⦄, D.near (C + a) u v → P.near (C + a) u v)
    (hMove : ∀ ⦃u v⦄, u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hInternal : ∀ ⦃u v⦄, D.comp a (P.ball z (2 * N)) u v →
      Close (p + 2 * E) (coord z u) (coord z v) → D.near C u v)
    (hY : residual ⊆ Y)
    (hAvoid : Disjoint residual (wall D P a N p old Y coord z c))
    (hx : x ∈ P.ball z N) (hc : c = cubeOf p (coord z x))
    (hPath : D.comp a residual x y) : D.near C x y := by
  let A := D.absorb a old (patch P N p coord z c)
  have hxA : x ∈ A :=
    D.subset_absorb a old _ ⟨P.mono (by omega) hx, hc ▸ inCube_cubeOf hp (coord z x)⟩
  have hBound : D.boundComp (A ∩ P.ball z (2 * N)) a C := by
    intro u v huv
    have hu := D.comp_start huv
    have hv := D.comp_end huv
    have hu' := inCube_of_enlargedPatch hOld hMove (D.subset_thicken A a hu.1) hu.2
    have hv' := inCube_of_enlargedPatch hOld hMove (D.subset_thicken A a hv.1) hv.2
    exact hInternal (D.comp_mono inter_subset_right le_rfl huv) (close_of_sameCube hu' hv')
  exact hBound (D.comp_residual_stays_in_patch P hY hAvoid hSmall hCompare hBound hxA hx hPath)

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutBorel -/
section

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableEq T]

/-- Keep a parameter fixed along every move, so Borel constructions can be used
simultaneously for all values of the parameter. -/
def withParameter (D : BorelNear X) : BorelNear (T × X) where
  near r x y := x.1 = y.1 ∧ D.near r x.2 y.2
  refl r x := ⟨rfl, D.refl r x.2⟩
  symm := by
    intro r x y h
    exact ⟨h.1.symm, D.symm r h.2⟩
  mono := by
    intro r s hrs x y h
    exact ⟨h.1, D.mono hrs h.2⟩
  triangle h h' := ⟨h.1.trans h'.1, D.triangle h.2 h'.2⟩
  zero h := Prod.ext h.1 (D.zero h.2)
  borel r :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      ((D.borel r).preimage ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  moves i x := (x.1, D.moves i x.2)
  measurable_moves i := measurable_fst.prodMk ((D.measurable_moves i).comp measurable_snd)
  moves_cover := by
    rintro r ⟨t, x⟩ ⟨t', y⟩ ⟨h, h'⟩
    obtain ⟨i, hi⟩ := D.moves_cover h'
    exact ⟨i, Prod.ext h hi⟩
  uniformly_finite := by
    classical
    intro r
    obtain ⟨N, hN⟩ := D.uniformly_finite r
    refine ⟨N, ?_⟩
    rintro ⟨t, x⟩
    obtain ⟨S, hS, hcov⟩ := hN x
    refine ⟨S.image (t, ·), Finset.card_image_le.trans hS, ?_⟩
    rintro ⟨u, y⟩ ⟨h, h'⟩
    exact Finset.mem_image.mpr ⟨y, hcov y h', Prod.ext h rfl⟩

theorem comp_withParameter_iff (D : BorelNear X) {A : Set (T × X)}
    {r : ℕ} {t u : T} {x y : X} :
    D.withParameter.comp r A (t, x) (u, y) ↔
      t = u ∧ D.comp r {w | (t, w) ∈ A} x y := by
  constructor
  · rintro ⟨hx, h⟩
    have hAux (b : T × X) (hb : Relation.ReflTransGen (D.withParameter.edge r A) (t, x) b) :
        t = b.1 ∧ D.comp r {w | (t, w) ∈ A} x b.2 := by
      induction hb with
      | refl => exact ⟨rfl, D.comp_refl hx⟩
      | @tail v w _ e ih =>
        have he := ih.1.trans e.2.2.1
        refine ⟨he, D.comp_trans ih.2 (D.comp_single (D.comp_end ih.2) ?_ e.2.2.2)⟩
        have hw := e.2.1
        rw [Set.mem_setOf_eq, he, Prod.eta]
        exact hw
    exact hAux _ h
  · rintro ⟨rfl, h⟩
    exact D.comp_map (B := D.withParameter) (t, ·) (fun _ h' => h') (fun _ _ _ _ e => ⟨rfl, e⟩) h

theorem thicken_withParameter_iff (D : BorelNear X) {A : Set (T × X)}
    {r : ℕ} {t : T} {x : X} :
    (t, x) ∈ D.withParameter.thicken A r ↔ x ∈ D.thicken {w | (t, w) ∈ A} r := by
  constructor
  · rintro ⟨⟨u, y⟩, hy, h, h'⟩
    change t = u at h
    subst u
    exact ⟨y, hy, h'⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨(t, y), hy, rfl, hxy⟩

theorem absorb_withParameter_iff (D : BorelNear X) {A B : Set (T × X)}
    {r : ℕ} {t : T} {x : X} :
    (t, x) ∈ D.withParameter.absorb r A B ↔
      x ∈ D.absorb r {w | (t, w) ∈ A} {w | (t, w) ∈ B} := by
  constructor
  · rintro (hx | ⟨⟨u, y⟩, hy, hxy⟩)
    · exact Or.inl hx
    · obtain ⟨rfl, hxy'⟩ := (D.comp_withParameter_iff).mp hxy
      exact Or.inr ⟨y, (D.thicken_withParameter_iff).mp hy, hxy'⟩
  · rintro (hx | ⟨y, hy, hxy⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨(t, y), (D.thicken_withParameter_iff).mpr hy,
        (D.comp_withParameter_iff).mpr ⟨rfl, hxy⟩⟩

end LocalHirschHyperfinite.BorelNear

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {X I : Type*} [MeasurableSpace X] [MeasurableEq X]

theorem measurableSet_wall_graph [MeasurableSpace (I → ℤ)] [MeasurableSingletonClass (I → ℤ)]
    [Countable (I → ℤ)] {D P : BorelNear X} {old Y : Set X} {a N p : ℕ}
    {coord : X → X → I → ℤ} (hOld : MeasurableSet old) (hY : MeasurableSet Y)
    (hCoord : Measurable fun q : X × X => coord q.1 q.2) (c : I → ℤ) :
    MeasurableSet {q : X × X | q.2 ∈ wall D P a N p old Y coord q.1 c} := by
  let A := D.withParameter.absorb a (Prod.snd ⁻¹' old)
    {q : X × X | q.2 ∈ patch P N p coord q.1 c}
  have hPatch : MeasurableSet {q : X × X | q.2 ∈ patch P N p coord q.1 c} :=
    (P.borel _).inter (hCoord (t := {w | InCube p 0 c w}) (Set.to_countable _).measurableSet)
  have hA : MeasurableSet A :=
    D.withParameter.measurableSet_absorb (hOld.preimage measurable_snd) hPatch
  have hA' (t : X) :
      {q : X | (t, q) ∈ A} = D.absorb a old (patch P N p coord t c) := by
    ext x
    exact D.absorb_withParameter_iff
  have he : {q : X × X | q.2 ∈ wall D P a N p old Y coord q.1 c} =
      (D.withParameter.thicken A a \ A) ∩ ({q : X × X | P.near (2 * N) q.1 q.2} ∩ Prod.snd ⁻¹' Y) := by
    ext q
    rcases q with ⟨t, x⟩
    have ht := D.thicken_withParameter_iff (A := A) (r := a) (t := t) (x := x)
    have hAa : (t,x) ∈ A ↔ x ∈ D.absorb a old (patch P N p coord t c) := by
      rw [← hA']
      rfl
    rw [hA'] at ht
    exact and_congr (and_congr ht.symm (not_congr hAa.symm)) Iff.rfl
  rw [he]
  exact ((D.withParameter.measurableSet_thicken hA a).diff hA).inter
    ((P.borel _).inter (hY.preimage measurable_snd))

variable {G : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableConstSMul G X]

/-- Centers in the same orbit can be enumerated from each point, giving a
Borel family even when there are uncountably many centers. -/
theorem exists_cellFamily_of_centered_sets [Countable I]
    (U : X → I → Set X) (B : Finset G)
    (hU : ∀ i, MeasurableSet {q : X × X | q.2 ∈ U q.1 i})
    (hCenter : ∀ ⦃x z i⦄, x ∈ U z i → moveRel (univ : Set G) x z)
    (hUnique : ∀ ⦃x z z' i i'⦄, x ∈ U z i → x ∈ U z' i' → z = z' ∧ i = i')
    (hMove : ∀ ⦃x y z i⦄, x ∈ U z i → y ∈ U z i → moveRel (B : Set G) x y) :
    ∃ F : CellFamily G X,
      (∀ x, x ∈ F.support ↔ ∃ z i, x ∈ U z i) ∧
      ∀ x y, F.rel x y ↔ ∃ z i, x ∈ U z i ∧ y ∈ U z i := by
  classical
  let dom : Set X := {x | ∃ z i, x ∈ U z i}
  let rel (x y : X) := ∃ z i, x ∈ U z i ∧ y ∈ U z i
  have hDom : MeasurableSet dom := by
    have he : dom = ⋃ (gi : G × I), {x | x ∈ U (gi.1 • x) gi.2} := by
      ext x
      change (∃ z i, x ∈ U z i) ↔ _
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, i, hx⟩
        obtain ⟨g, _, rfl⟩ := hCenter hx
        exact ⟨(g, i), hx⟩
      · rintro ⟨⟨g, i⟩, h⟩
        exact ⟨g • x, i, h⟩
    rw [he]
    exact MeasurableSet.iUnion fun gi =>
      (hU gi.2).preimage ((measurable_const_smul gi.1).prodMk measurable_id)
  have hRel : BorelRel rel := by
    have he : {q : X × X | rel q.1 q.2} = ⋃ gi : G × I,
        {q : X × X | q.1 ∈ U (gi.1 • q.1) gi.2 ∧ q.2 ∈ U (gi.1 • q.1) gi.2} := by
      ext q
      change (∃ z i, q.1 ∈ U z i ∧ q.2 ∈ U z i) ↔ _
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, i, hx, hy⟩
        obtain ⟨g, _, rfl⟩ := hCenter hx
        exact ⟨(g, i), hx, hy⟩
      · rintro ⟨⟨g, i⟩, hx, hy⟩
        exact ⟨g • q.1, i, hx, hy⟩
    change MeasurableSet {q : X × X | rel q.1 q.2}
    rw [he]
    apply MeasurableSet.iUnion
    intro gi
    have hf : Measurable (fun q : X × X => gi.1 • q.1) :=
      (measurable_const_smul gi.1).comp measurable_fst
    exact ((hU gi.2).preimage (hf.prodMk measurable_fst)).inter
      ((hU gi.2).preimage (hf.prodMk measurable_snd))
  let F : CellFamily G X := {
    support := dom
    rel := rel
    measurable_support := hDom
    measurable_rel := hRel
    endpoints_mem := by rintro x y ⟨z, i, hx, hy⟩; exact ⟨⟨z, i, hx⟩, ⟨z, i, hy⟩⟩
    refl := by rintro x ⟨z, i, h⟩; exact ⟨z, i, h, h⟩
    symm := by rintro x y ⟨z, i, hx, hy⟩; exact ⟨z, i, hy, hx⟩
    trans := by
      rintro x y w ⟨z, i, hx, hy⟩ ⟨z', i', hy', hw⟩
      obtain ⟨rfl, rfl⟩ := hUnique hy hy'
      exact ⟨z, i, hx, hw⟩
    finite_class := by
      intro x
      refine ((B.image (· • x)).finite_toSet).subset ?_
      rintro y ⟨z, i, hx, hy⟩
      obtain ⟨g, hg, rfl⟩ := hMove hx hy
      exact Finset.mem_image_of_mem _ hg
    within_orbit := by
      rintro x y ⟨z, i, hx, hy⟩
      obtain ⟨g, _, he⟩ := hMove hx hy
      exact ⟨g, mem_univ _, he⟩ }
  exact ⟨F, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutOverlay -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {G X J : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Combine two Borel cell families whose domains are disjoint. -/
def overlay (F H : CellFamily G X) (hDisj : Disjoint F.support H.support) : CellFamily G X where
  support := F.support ∪ H.support
  rel x y := F.rel x y ∨ H.rel x y
  measurable_support := F.measurable_support.union H.measurable_support
  measurable_rel := F.measurable_rel.union H.measurable_rel
  endpoints_mem := by
    intro x y hxy
    rcases hxy with h | h
    · have hxy := F.endpoints_mem h
      exact ⟨Or.inl hxy.1, Or.inl hxy.2⟩
    · have hxy := H.endpoints_mem h
      exact ⟨Or.inr hxy.1, Or.inr hxy.2⟩
  refl := by
    rintro x (h | h)
    · exact Or.inl (F.refl h)
    · exact Or.inr (H.refl h)
  symm := by
    rintro x y (h | h)
    · exact Or.inl (F.symm h)
    · exact Or.inr (H.symm h)
  trans := by
    rintro x y z (h | h) (h' | h')
    · exact Or.inl (F.trans h h')
    · exact False.elim (Set.disjoint_left.mp hDisj (F.endpoints_mem h).2 (H.endpoints_mem h').1)
    · exact False.elim (Set.disjoint_left.mp hDisj (F.endpoints_mem h').1 (H.endpoints_mem h).2)
    · exact Or.inr (H.trans h h')
  finite_class := fun x => (F.finite_class x).union (H.finite_class x)
  within_orbit := by
    rintro x y (h | h)
    · exact F.within_orbit h
    · exact H.within_orbit h

/-- Inverse images of the support under the test labels. Symmetric labels
give the union of translates used in the cutting argument. -/
def translated (S : J → G) (U : Set X) : Set X := {x | ∃ j, S j • x ∈ U}

theorem translated_overlay (S : J → G) (F H : CellFamily G X) (hDisj) :
    translated S (overlay F H hDisj).support = translated S F.support ∪ translated S H.support := by
  ext x
  simp only [translated, overlay, Set.mem_ofPred_eq, Set.mem_union, exists_or]

theorem subset_translated {S : J → G} (j : J) (hId : S j = 1) (U : Set X) :
    U ⊆ translated S U := by
  intro x hx
  exact ⟨j, by rwa [hId, one_smul]⟩

theorem disjoint_translated_of_avoids {S : J → G} {U V : Set X}
    (hInv : ∀ j, ∃ k, S k = (S j)⁻¹)
    (hAvoid : Disjoint (translated S U) V) :
    Disjoint U (translated S V) := by
  rw [Set.disjoint_left] at hAvoid ⊢
  rintro x hx ⟨j, hj⟩
  obtain ⟨k, hk⟩ := hInv j
  exact hAvoid ⟨k, by rwa [hk, inv_smul_smul]⟩ hj

theorem overlay_separated {S : Finset G} {F H : CellFamily G X} {hDisj}
    (hF : F.Separated (moveRel (S : Set G)))
    (hH : H.Separated (moveRel (S : Set G)))
    (hCross : ∀ ⦃x y⦄, x ∈ F.support → y ∈ H.support → ¬ moveRel (S : Set G) x y)
    (hInv : ∀ g ∈ S, g⁻¹ ∈ S) :
    (overlay F H hDisj).Separated (moveRel (S : Set G)) := by
  rintro x y (hx | hx) (hy | hy) hxy
  · exact Or.inl (hF hx hy hxy)
  · exact False.elim (hCross hx hy hxy)
  · obtain ⟨g, hg, rfl⟩ := hxy
    exact False.elim (hCross hy hx ⟨g⁻¹, hInv g hg, inv_smul_smul _ _⟩)
  · exact Or.inr (hH hx hy hxy)

theorem overlay_move [DecidableEq G] {F H : CellFamily G X} {hDisj} {B C : Finset G}
    (hF : ∀ ⦃x y⦄, F.rel x y → moveRel (B : Set G) x y)
    (hH : ∀ ⦃x y⦄, H.rel x y → moveRel (C : Set G) x y)
    {x y : X} (h : (overlay F H hDisj).rel x y) :
    moveRel ((B ∪ C : Finset G) : Set G) x y := by
  rcases h with h | h
  · obtain ⟨g, hg, he⟩ := hF h
    exact ⟨g, Finset.mem_union_left _ hg, he⟩
  · obtain ⟨g, hg, he⟩ := hH h
    exact ⟨g, Finset.mem_union_right _ hg, he⟩

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutState -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {G X I : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

def parity (c : I → ℤ) (i : I) : Fin 2 := ⟨(c i % 2).toNat, by
  have h₀ := Int.emod_nonneg (c i) (by decide : (2 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos (c i) (by decide : (0 : ℤ) < 2)
  omega⟩

def parityCoords (j : I → Fin 2) (i : I) : ℤ := (j i).val

theorem sameParity_parity (c : I → ℤ) : SameParity (parityCoords (parity c)) c := by
  intro i
  change (((c i % 2).toNat : ℕ) : ℤ) % 2 = c i % 2
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_emod]

structure State (D : BorelNear X) (a : ℕ) (Y : Set X) (S : Finset G) (A : Set G)
    (I : Type*) (B : ℕ) where
  families : I → CellFamily G X
  labels : Finset G
  labels_mem : ∀ g ∈ labels, g ∈ A
  support_subset : ∀ i, (families i).support ⊆ Y
  separated : ∀ i, (families i).Separated (moveRel (S : Set G))
  moves : ∀ i ⦃x y⦄, (families i).rel x y → moveRel (labels : Set G) x y
  bounded : ∀ i, D.boundComp (translated (fun j : S => (j : G)) (families i).support) a B

variable {D : BorelNear X} {a : ℕ} {Y : Set X} {S : Finset G} {A : Set G} {B : ℕ}

def State.uncovered (F : State D a Y S A I B) : Set X :=
  Y \ ⋃ i, (F.families i).support

def State.Protects (F : State D a Y S A I B) (Z : Set X) (C : ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ Z → D.comp a F.uncovered x y → D.near C x y

theorem State.uncovered_antitone {B' : ℕ} {F : State D a Y S A I B} {F' : State D a Y S A I B'}
    (h : ∀ i, (F.families i).support ⊆ (F'.families i).support) : F'.uncovered ⊆ F.uncovered := by
  rintro x ⟨hx, hN⟩
  refine ⟨hx, ?_⟩
  intro hmem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  exact hN (Set.mem_iUnion.mpr ⟨i, h i hi⟩)

theorem State.protects_mono {B' C C' : ℕ} {F : State D a Y S A I B} {F' : State D a Y S A I B'}
    {Z' Z : Set X} (hC : C ≤ C') (hZ : Z' ⊆ Z)
    (h : ∀ i, (F.families i).support ⊆ (F'.families i).support) (hP : F.Protects Z C) :
    F'.Protects Z' C' := by
  intro x y hx hxy
  exact D.mono hC (hP (hZ hx) (D.comp_mono (State.uncovered_antitone h) le_rfl hxy))

def emptyCell : CellFamily G X where
  support := ∅
  rel := fun _ _ => False
  measurable_support := MeasurableSet.empty
  measurable_rel := MeasurableSet.empty
  endpoints_mem := by rintro _ _ ⟨⟩
  refl := by rintro _ ⟨⟩
  symm := by rintro _ _ ⟨⟩
  trans := by rintro _ _ _ ⟨⟩
  finite_class := fun _ => Set.finite_empty
  within_orbit := by rintro _ _ ⟨⟩

def State.empty : State D a Y S A I 0 where
  families := fun _ => emptyCell
  labels := ∅
  labels_mem := by simp
  support_subset := fun _ => Set.empty_subset _
  separated := by intro i x y hx; exact hx.elim
  moves := by intro i x y h; exact h.elim
  bounded := by rintro i x y ⟨⟨_, h⟩, _⟩; exact h.elim

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutAddWalls -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {G X I : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X] [Finite I]

theorem add_walls {D P : BorelNear X} {a N p B E E' C : ℕ}
    {S : Finset G} {Y Z : Set X} {A : Set G}
    (F : State D a Y S A (I → Fin 2) B)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    {coord : X → X → I → ℤ} (hCoord : Measurable (fun q : X × X => coord q.1 q.2))
    {L : Finset G} (hL : ∀ g ∈ L, g ∈ A)
    (hCenter : ∀ ⦃z x⦄, P.near (2 * N) z x → moveRel (univ : Set G) x z)
    (hLMove : ∀ ⦃x y⦄, P.near (4 * N) x y → moveRel (L : Set G) x y)
    (hSmall : 2 * (S.card * (C + (B + 2 * a)) + (B + 2 * a)) ≤ N)
    (hSmall' : C + a ≤ N) (hMargin : 2 * E + E' < p)
    (hCompare : ∀ ⦃u v⦄, D.near (C + a) u v → P.near (C + a) u v)
    (hMove : ∀ ⦃z u v⦄, z ∈ Z → u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hCross : ∀ ⦃s t : S⦄ ⦃x y z z'⦄, z ∈ Z → z' ∈ Z →
      s.val • x ∈ P.ball z (2 * N) → t.val • y ∈ P.ball z' (2 * N) →
      s.val • x ∈ Y → t.val • y ∈ Y → D.near (B + 2 * a) x y →
      z = z' ∧ Close E' (coord z (s.val • x)) (coord z' (t.val • y)))
    (hLocal : ∀ ⦃s : S⦄ ⦃x y z⦄, z ∈ Z →
      s.val • x ∈ P.ball z (2 * N) → s.val • y ∈ P.ball z (2 * N) →
      Close (p + 2 * E) (coord z (s.val • x)) (coord z (s.val • y)) →
      D.near N x y → D.near C x y)
    (hInternal : ∀ ⦃z u v⦄, z ∈ Z → D.comp a (P.ball z (2 * N)) u v →
      Close (p + 2 * E) (coord z u) (coord z v) → D.near C u v) :
    ∃ F' : State D a Y S A (I → Fin 2) (max B (S.card * (C + (B + 2 * a)) + 2 * (a + B))),
      (∀ j, (F.families j).support ⊆ (F'.families j).support) ∧
      F'.Protects (⋃ z ∈ Z, P.ball z N) C := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  letI : Nonempty S := ⟨⟨1, hS1⟩⟩
  let idS : S := ⟨1, hS1⟩
  let act (s : S) (x : X) := (s : G) • x
  let old (j : I → Fin 2) := translated (fun s : S => (s : G)) (F.families j).support
  let U (j : I → Fin 2) (z : X) (c : I → ℤ) : Set X :=
    {x | z ∈ Z ∧ SameParity (parityCoords j) c ∧ x ∈ wall D P a N p (old j) Y coord z c}
  have hOld (j : I → Fin 2) : MeasurableSet (old j) := by
    have he : old j = ⋃ s : S, (fun x : X => s.val • x) ⁻¹' (F.families j).support := by
      ext x
      simp [old, translated]
    rw [he]
    exact MeasurableSet.iUnion (fun s => (F.families j).measurable_support.preimage
      (measurable_const_smul s.val))
  have hStage (j : I → Fin 2) :=
    one_step (J := S) (par := parityCoords j) (act := act) (F.bounded j)
      (by simpa only [Fintype.card_coe] using hSmall) hMargin hMove hCross hLocal
  have hCells (j : I → Fin 2) :=
    exists_cellFamily_of_centered_sets (U j) L
      (fun c => (hZ.preimage measurable_fst).inter ((MeasurableSet.const _).inter
        (measurableSet_wall_graph (hOld j) hY hCoord c)))
      (fun _ _ _ hx => hCenter (wall_subset_patchBall hx.2.2))
      (by
        intro x z z' c c' hx hy
        have hh := (hStage j).1 (s := idS) (t := idS)
          (i := (⟨z, hx.1⟩, ⟨c, hx.2.1⟩)) (i' := (⟨z', hy.1⟩, ⟨c', hy.2.1⟩))
          (x := x) (y := x) (by simpa only [act, idS, one_smul] using hx.2.2)
          (by simpa only [act, idS, one_smul] using hy.2.2) (D.refl _ x)
        exact ⟨congrArg (fun i : WallIndex Z (parityCoords j) => i.1.val) hh,
          congrArg (fun i : WallIndex Z (parityCoords j) => i.2.val) hh⟩)
      (fun _ _ _ _ hx hy => hLMove (near_of_two_wall_points hx.2.2 hy.2.2))
  choose H hH using hCells
  have hAvoid (j : I → Fin 2) : Disjoint (old j) (H j).support := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨z, c, _, _, hwall⟩ := (hH j).1 x |>.mp hx'
    exact Set.disjoint_left.mp wall_avoids_old hx hwall
  have hDisj (j : I → Fin 2) : Disjoint (F.families j).support (H j).support :=
    (hAvoid j).mono_left (subset_translated idS rfl _)
  have hHSep (j : I → Fin 2) : (H j).Separated (moveRel (S : Set G)) := by
    intro x y hx hy hxy
    obtain ⟨z, c, hxZ, hxC, hxW⟩ := (hH j).1 x |>.mp hx
    obtain ⟨z', c', hyZ, hyC, hyW⟩ := (hH j).1 y |>.mp hy
    obtain ⟨s, hs, rfl⟩ := hxy
    have hh := (hStage j).1 (s := idS) (t := ⟨s, hs⟩)
      (x := x) (y := x)
      (i := (⟨z, hxZ⟩, ⟨c, hxC⟩)) (i' := (⟨z', hyZ⟩, ⟨c', hyC⟩))
      (by simpa only [act, idS, one_smul] using hxW) hyW (D.refl _ x)
    have hZ' := congrArg (fun i : WallIndex Z (parityCoords j) => i.1.val) hh
    have hC' := congrArg (fun i : WallIndex Z (parityCoords j) => i.2.val) hh
    change z = z' at hZ'
    change c = c' at hC'
    subst z'
    subst c'
    exact ((hH j).2 _ _).mpr ⟨z, c, ⟨hxZ, hxC, hxW⟩, ⟨hyZ, hyC, hyW⟩⟩
  have hHEq (j : I → Fin 2) :
      translated (fun s : S => (s : G)) (H j).support =
      BorelNear.translatedSupport
        (fun i : WallIndex Z (parityCoords j) => wall D P a N p (old j) Y coord i.1 i.2) act := by
    ext x
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨z, c, hz, hc, hU⟩ := (hH j).1 _ |>.mp hs
      exact ⟨(⟨z, hz⟩, ⟨c, hc⟩), s, hU⟩
    · rintro ⟨⟨⟨z, hz⟩, ⟨c, hc⟩⟩, s, hs⟩
      exact ⟨s, ((hH j).1 _).mpr ⟨z, c, hz, hc, hs⟩⟩
  let F' : State D a Y S A (I → Fin 2) (max B (S.card * (C + (B + 2 * a)) + 2 * (a + B))) := {
    families := fun j => overlay (F.families j) (H j) (hDisj j)
    labels := F.labels ∪ L
    labels_mem := by
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact F.labels_mem _ h
      · exact hL _ h
    support_subset := by
      rintro j x (hx | hx)
      · exact F.support_subset j hx
      · obtain ⟨_, _, _, _, hx⟩ := ((hH j).1 x).mp hx
        exact wall_subset_domain hx
    separated := fun j => overlay_separated (F.separated j) (hHSep j)
      (fun _ _ hx hy ⟨s, hs, hxy⟩ => Set.disjoint_left.mp (hAvoid j)
        ⟨⟨s⁻¹, hSinv s hs⟩, by rwa [← hxy, inv_smul_smul]⟩ hy) hSinv
    moves := by
      intro j x y h
      refine overlay_move (F := F.families j) (H := H j) (B := F.labels) (C := L)
        (fun _ _ hh => F.moves j hh) ?_ h
      intro u v hh
      obtain ⟨_, _, hx, hy⟩ := ((hH j).2 _ _).mp hh
      exact hLMove (near_of_two_wall_points hx.2.2 hy.2.2)
    bounded := by
      intro j
      rw [translated_overlay, hHEq]
      simpa only [Fintype.card_coe] using (hStage j).2 }
  refine ⟨F', fun _ => subset_union_left, ?_⟩
  intro x y hx hxy
  obtain ⟨z, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hz, hBall⟩ := Set.mem_iUnion.mp hx
  let c := cubeOf p (coord z x)
  let j := parity c
  have hDis : Disjoint F'.uncovered (wall D P a N p (old j) Y coord z c) := by
    rw [Set.disjoint_left]
    intro w hw hWall
    have hHmem : w ∈ (H j).support :=
      ((hH j).1 w).mpr ⟨z, c, hz, sameParity_parity c, hWall⟩
    exact hw.2 (Set.mem_iUnion.mpr ⟨j, Or.inr hHmem⟩)
  exact bound_residual_at_center (F.bounded j) (by omega) hSmall' hCompare
    (fun _ _ => hMove hz) (fun _ _ => hInternal hz) Set.sdiff_subset hDis hBall rfl hxy

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutChart -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord

variable {G X I : Type*} [Group G] [MulAction G X]

/-- An integral coordinate system at a center whose short fixing words vanish. -/
def GoodChart (B : Finset G) (N : ℕ) (φ : G →* Multiplicative (I → ℤ)) (z : X) :
    Prop :=
  ∀ u, IsWord B (10 * N) u → u • z = z → φ u = 1

theorem goodChart_same_coord {B : Finset G} {N : ℕ}
    {φ : G →* Multiplicative (I → ℤ)} {z : X}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hz : GoodChart B N φ z) {u v : G} (hu : IsWord B (4 * N) u)
    (hv : IsWord B (4 * N) v) (hEq : u • z = v • z) :
    φ u = φ v := by
  have hfix : (v⁻¹ * u) • z = z := by rw [mul_smul, hEq, inv_smul_smul]
  have hw := word_mono (fun _ h => h) (show 4 * N + 4 * N ≤ 10 * N by omega)
    (word_mul (word_inv hInv hv) hu)
  have hh := hz _ hw hfix
  rw [map_mul, map_inv, inv_mul_eq_one] at hh
  exact hh.symm

/-- The coordinate of a point in the word ball about its center. -/
noncomputable def localCoord (B : Finset G) (N : ℕ) (Z : Set X)
    (φ : X → G →* Multiplicative (I → ℤ)) (z x : X) : I → ℤ := by
  classical
  exact if h : z ∈ Z ∧ ∃ u, IsWord B (4 * N) u ∧ u • z = x then
    (φ z h.2.choose).toAdd else 0

theorem localCoord_eq {B : Finset G} {N : ℕ} {Z : Set X}
    {φ : X → G →* Multiplicative (I → ℤ)}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    {z x : X} (hzZ : z ∈ Z) (hz : GoodChart B N (φ z) z)
    {u : G} (hu : IsWord B (4 * N) u) (he : u • z = x) :
    localCoord B N Z φ z x = (φ z u).toAdd := by
  classical
  have hs : z ∈ Z ∧ ∃ g, IsWord B (4 * N) g ∧ g • z = x := ⟨hzZ, u, hu, he⟩
  rw [localCoord, dif_pos hs]
  congr 1
  exact goodChart_same_coord hInv hz hs.2.choose_spec.1 hu (hs.2.choose_spec.2.trans he.symm)

theorem localCoord_move {B : Finset G} {N : ℕ} {Z : Set X}
    {φ : X → G →* Multiplicative (I → ℤ)}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart B N (φ z) z)
    (hx : ∃ u, IsWord B (4 * N) u ∧ u • z = x)
    (hy : ∃ v, IsWord B (4 * N) v ∧ v • z = y)
    {b : G} (hb : IsWord B (2 * N) b) (hby : b • x = y) :
    localCoord B N Z φ z y - localCoord B N Z φ z x = (φ z b).toAdd := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, hev⟩ := hy
  rw [localCoord_eq hInv hzZ hz hv hev, localCoord_eq hInv hzZ hz hu rfl]
  have hf : (v⁻¹ * (b * u)) • z = z := by rw [mul_smul, mul_smul, hby, ← hev, inv_smul_smul]
  have hw := word_mul (word_inv hInv hv) (word_mul hb hu)
  have hw' := word_mono (fun _ h => h)
    (show 4 * N + (2 * N + 4 * N) ≤ 10 * N by omega) hw
  have hzero := hz _ hw' hf
  simp only [map_mul, map_inv] at hzero
  have hadd := congrArg Multiplicative.toAdd hzero
  change -(φ z v).toAdd + ((φ z b).toAdd + (φ z u).toAdd) = 0 at hadd
  calc
    (φ z v).toAdd - (φ z u).toAdd =
        (φ z b).toAdd - (-(φ z v).toAdd + ((φ z b).toAdd + (φ z u).toAdd)) := by abel
    _ = (φ z b).toAdd := by rw [hadd, sub_zero]

variable [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

theorem measurable_localCoord [Countable G] [MeasurableSpace (I → ℤ)]
    {B : Finset G} {N : ℕ} {Z : Set X} {φ : X → G →* Multiplicative (I → ℤ)}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (hZ : MeasurableSet Z)
    (hGood : ∀ z ∈ Z, GoodChart B N (φ z) z)
    (hφ : ∀ u : G, Measurable (fun z => (φ z u).toAdd)) :
    Measurable (fun zx : X × X => localCoord B N Z φ zx.1 zx.2) := by
  classical
  let V (u : G) : Set (X × X) :=
    {zx | zx.1 ∈ Z ∧ IsWord B (4 * N) u ∧ u • zx.1 = zx.2}
  have hV (u : G) : MeasurableSet (V u) :=
    (hZ.preimage measurable_fst).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun ((measurable_const_smul u).comp measurable_fst) measurable_snd))
  intro U hU
  let V₀ := (⋃ u, V u)ᶜ
  have hV₀ : MeasurableSet V₀ := (MeasurableSet.iUnion hV).compl
  have hEq : (fun zx : X × X => localCoord B N Z φ zx.1 zx.2) ⁻¹' U =
      (V₀ ∩ {zx | (0 : I → ℤ) ∈ U}) ∪ ⋃ u, V u ∩ (fun zx : X × X => (φ zx.1 u).toAdd) ⁻¹' U := by
    ext zx
    change localCoord B N Z φ zx.1 zx.2 ∈ U ↔ _
    by_cases h : zx ∈ ⋃ u, V u
    · obtain ⟨u, hz, hu, hex⟩ := Set.mem_iUnion.mp h
      rw [localCoord_eq hInv hz (hGood _ hz) hu hex]
      constructor
      · intro hq
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, ⟨hz, hu, hex⟩, hq⟩)
      · rintro (⟨hj, _⟩ | hj)
        · exact (hj h).elim
        · obtain ⟨v, ⟨hz', hv, hev⟩, hq⟩ := Set.mem_iUnion.mp hj
          have hh := goodChart_same_coord hInv (hGood _ hz) hv hu (hev.trans hex.symm)
          change (φ zx.1 v).toAdd ∈ U at hq
          simpa only [hh] using hq
    · have hNeg : ¬(zx.1 ∈ Z ∧ ∃ g, IsWord B (4 * N) g ∧ g • zx.1 = zx.2) := by
        rintro ⟨hz, g, hg, he⟩
        exact h (Set.mem_iUnion.mpr ⟨g, hz, hg, he⟩)
      rw [localCoord, dif_neg hNeg]
      constructor
      · exact fun hq => Or.inl ⟨h, hq⟩
      · rintro (⟨_, hq⟩ | hj)
        · exact hq
        · obtain ⟨u, ⟨hu, _⟩⟩ := Set.mem_iUnion.mp hj
          exact (h (Set.mem_iUnion.mpr ⟨u, hu⟩)).elim
  rw [hEq]
  exact (hV₀.inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun u => (hV u).inter (hU.preimage ((hφ u).comp measurable_fst)))

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutProjection -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set

/-- Finitely many subspaces, each of dimension at most `d`, admit a common
linear coordinate map into `d` coordinates that is injective on each. -/
theorem exists_common_coordinates {I k V : Type*} [Finite I] [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (P : I → Submodule k V) (d : ℕ) (hd : ∀ i, Module.finrank k (P i) ≤ d) :
    ∃ f : V →ₗ[k] (Fin d → k), ∀ i, Set.InjOn f (P i : Set V) := by
  classical
  induction d generalizing P with
  | zero =>
      refine ⟨0, ?_⟩
      intro i x hx y hy _
      have hi : P i = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hd i))
      have hzero : (P i : Set V) = {0} := by simp [hi]
      rw [hzero, Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm
  | succ d ih =>
      let T := {i : I // P i ≠ ⊥}
      have hv (i : T) : ∃ v ∈ P i.val, v ≠ 0 := by
        by_contra! h
        apply i.property
        apply bot_unique
        intro x hx
        exact (Submodule.mem_bot k).mpr (h x hx)
      choose v hvm hvn using hv
      obtain ⟨ℓ, hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := k) v hvn
      let Q (i : I) : Submodule k V := P i ⊓ LinearMap.ker ℓ
      have hQ (i : I) : Module.finrank k (Q i) ≤ d := by
        by_cases hi : P i = ⊥
        · change Module.finrank k ↥(P i ⊓ LinearMap.ker ℓ) ≤ d
          rw [hi, bot_inf_eq, finrank_bot]
          exact Nat.zero_le _
        · have hlt : Q i < P i := by
            apply lt_of_le_of_ne inf_le_left
            intro hEq
            let j : T := ⟨i, hi⟩
            have hmem : v j ∈ P i ⊓ LinearMap.ker ℓ := by
              rw [hEq]
              exact hvm j
            exact hℓ j (LinearMap.mem_ker.mp hmem.2)
          exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le (hd i))
      obtain ⟨g, hg⟩ := ih Q hQ
      let f : V →ₗ[k] (Fin (d + 1) → k) :=
        LinearMap.pi (Fin.cons ℓ (fun j => (LinearMap.proj j).comp g))
      refine ⟨f, ?_⟩
      intro i x hx y hy hf
      have hlxy : ℓ x = ℓ y := by simpa [f] using congrFun hf 0
      have hgxy : g x = g y := by
        funext j
        simpa [f] using congrFun hf j.succ
      have hxy : x - y ∈ Q i := ⟨(P i).sub_mem hx hy, LinearMap.mem_ker.mpr
        (by rw [map_sub, hlxy, sub_self])⟩
      have heq : g (x - y) = g 0 := by rw [map_sub, hgxy, sub_self, map_zero]
      exact sub_eq_zero.mp (hg i hxy ((Q i).zero_mem) heq)

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutRational -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set TensorProduct
open scoped BigOperators

/-- Rationalization of an abelian group. -/
abbrev Rationalized (A : Type*) [AddCommGroup A] :=
  ℚ ⊗[ℤ] A

/-- The natural additive map into the rationalization. -/
def rationalize (A : Type*) [AddCommGroup A] : A →+ Rationalized A :=
  (TensorProduct.mk ℤ ℚ A 1).toAddMonoidHom

/-- Vanishing in a rationalization is equivalent to an integer torsion
witness. This is the localization argument from the Local Hirsch project. -/
theorem rationalize_eq_zero_iff {A : Type*} [AddCommGroup A] (a : A) :
    rationalize A a = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  let t := TensorProduct.mk ℤ ℚ A 1
  let S := nonZeroDivisors ℤ
  haveI : IsLocalizedModule S t := IsLocalization.tensorProduct_isLocalizedModule S ℚ
  change t a = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff S t]
  constructor
  · rintro ⟨s, hs⟩
    have hs' : (s : ℤ) ≠ 0 := nonZeroDivisors.ne_zero s.property
    change (s : ℤ) • a = 0 at hs
    refine ⟨(s : ℤ).natAbs, Nat.pos_of_ne_zero (fun h => hs' (Int.natAbs_eq_zero.mp h)), ?_⟩
    rcases Int.natAbs_eq (s : ℤ) with h | h
    · rw [h] at hs
      simpa only [natCast_zsmul] using hs
    · rw [h, neg_smul, natCast_zsmul, neg_eq_zero] at hs
      exact hs
  · rintro ⟨n, hn, ha⟩
    have hne : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
    change (n : ℤ) • a = 0
    simpa only [natCast_zsmul] using ha

theorem baseChange_rationalize {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (x : A) :
    f.baseChange ℚ (rationalize A x) = rationalize B (f x) := by
  exact f.baseChange_tmul 1 x

/-- A point of an integer group is in the rational span of a subgroup
exactly when a positive multiple lies in the subgroup. -/
theorem rationalize_mem_span_iff {A : Type*} [AddCommGroup A] (K : AddSubgroup A) (a : A) :
    rationalize A a ∈ Submodule.span ℚ (rationalize A '' (K : Set A)) ↔
      ∃ n : ℕ, 0 < n ∧ n • a ∈ K := by
  set Q := K.toIntSubmodule with hQ
  let f := Q.mkQ.baseChange ℚ
  constructor
  · intro h
    have hle : Submodule.span ℚ (rationalize A '' (K : Set A)) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      have hz' : Q.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hz
      apply LinearMap.mem_ker.mpr
      change Q.mkQ.baseChange ℚ (rationalize A z) = 0
      rw [baseChange_rationalize, hz', map_zero]
    have hzero : rationalize (A ⧸ Q) (Q.mkQ a) = 0 := by
      rw [← baseChange_rationalize]
      exact LinearMap.mem_ker.mp (hle h)
    obtain ⟨n, hn, h⟩ := (rationalize_eq_zero_iff _).mp hzero
    refine ⟨n, hn, (Submodule.Quotient.mk_eq_zero Q).mp ?_⟩
    rw [← Q.mkQ_apply, map_nsmul]
    exact h
  · rintro ⟨n, hn, h⟩
    have hz : rationalize A (n • a) ∈ Submodule.span ℚ (rationalize A '' (K : Set A)) :=
      Submodule.subset_span ⟨n • a, h, rfl⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hz
    exact (Submodule.smul_mem_iff _ (by exact_mod_cast hn.ne')).mp hz

/-- A finitely generated abelian group has finite rationalization rank. -/
theorem finite_rationalized (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    Module.Finite ℚ (Rationalized A) := by
  haveI : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  infer_instance

/-- A homomorphism from a finitely generated abelian group into finitely many
rational coordinates becomes integral after one common scaling. -/
theorem exists_integral_scaling {A I : Type*} [AddCommGroup A] [AddGroup.FG A] [Fintype I]
    (f : A →+ (I → ℚ)) :
    ∃ (m : ℕ), 0 < m ∧ ∃ F : A →+ (I → ℤ),
      ∀ a i, (F a i : ℚ) = (m : ℚ) * f a i := by
  classical
  have fg : (⊤ : AddSubgroup A).FG := AddGroup.fg_def.mp inferInstance
  obtain ⟨T, hT⟩ := fg
  let m := ∏ q ∈ T ×ˢ (Finset.univ : Finset I), (f q.1 q.2).den
  have hm : 0 < m := Finset.prod_pos (by intro q _; exact (f q.1 q.2).den_pos)
  let K : AddSubgroup A := {
    carrier := {a | ∀ i, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * f a i}
    add_mem' := by
      rintro a b ha hb i
      obtain ⟨u, hu⟩ := ha i
      obtain ⟨v, hv⟩ := hb i
      exact ⟨u + v, by simp only [Int.cast_add, hu, hv, map_add, Pi.add_apply, mul_add]⟩
    zero_mem' := by intro i; exact ⟨0, by simp⟩
    neg_mem' := by
      rintro a ha i
      obtain ⟨u, hu⟩ := ha i
      exact ⟨-u, by simp only [Int.cast_neg, hu, map_neg, Pi.neg_apply, mul_neg]⟩ }
  have hTK : (T : Set A) ⊆ K := by
    intro a ha i
    let q := f a i
    have hD : q.den ∣ m := by
      have hai : (a, i) ∈ T ×ˢ (Finset.univ : Finset I) :=
        Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩
      exact Finset.dvd_prod_of_mem (fun e : A × I => (f e.1 e.2).den) hai
    obtain ⟨r, hr⟩ := hD
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hqd : q * (q.den : ℚ) = (q.num : ℚ) := (eq_div_iff hden).mp q.num_div_den.symm
    refine ⟨(r : ℤ) * q.num, ?_⟩
    change (((r : ℤ) * q.num : ℤ) : ℚ) = (m : ℚ) * q
    rw [Int.cast_mul, Int.cast_natCast, hr, Nat.cast_mul, ← hqd]
    calc
      (r : ℚ) * (q * (q.den : ℚ)) = q * ((r : ℚ) * (q.den : ℚ)) := mul_left_comm ..
      _ = q * ((q.den : ℚ) * (r : ℚ)) := by rw [mul_comm (r : ℚ) (q.den : ℚ)]
      _ = ((q.den : ℚ) * (r : ℚ)) * q := mul_comm ..
  have hK : (⊤ : AddSubgroup A) ≤ K := by
    rw [← hT, AddSubgroup.closure_le]
    exact hTK
  have ex (a : A) (i : I) : ∃ z : ℤ, (z : ℚ) = (m : ℚ) * f a i :=
    (hK (AddSubgroup.mem_top a)) i
  choose F hF using ex
  let g : A →+ (I → ℤ) := {
    toFun := F
    map_zero' := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simpa only [hF, map_zero, Pi.zero_apply, mul_zero, Int.cast_zero]
    map_add' a b := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simp only [Pi.add_apply, Int.cast_add, hF, map_add, mul_add] }
  exact ⟨m, hm, g, hF⟩

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutIntegral -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set TensorProduct

theorem finrank_rationalized_eq_abelianRank (A : Type*) [CommGroup A] :
    Module.finrank ℚ (Rationalized (Additive A)) = MetabelianHyperfinite.abelianRank A :=
  ((Abelianization.equivOfComm (H := A)).toAdditive.toIntLinearEquiv.baseChange
    ℤ ℚ (Additive A) (Additive (Abelianization A))).finrank_eq

/-- Choose one integer coordinate system which kills the specified subgroup,
and whose only remaining kernels on the distinguished subgroups are torsion
modulo that subgroup. -/
theorem exists_integral_coordinates {A I : Type*} [AddCommGroup A] [AddGroup.FG A] [Finite I]
    (D : I → Type*) [∀ i, AddCommGroup (D i)] [∀ i, AddGroup.FG (D i)]
    (e : (i : I) → D i →+ A) (K : AddSubgroup A) (d : ℕ)
    (hRank : ∀ i, Module.finrank ℚ (Rationalized (D i)) ≤ d) :
    ∃ Φ : A →+ (Fin d → ℤ), (∀ a ∈ K, Φ a = 0) ∧
      ∀ i v, Φ (e i v) = 0 → ∃ n : ℕ, 0 < n ∧ n • e i v ∈ K := by
  classical
  let Q := K.toIntSubmodule
  let V := Rationalized (A ⧸ Q)
  haveI : AddGroup.FG (A ⧸ Q) :=
    AddGroup.fg_of_surjective (f := Q.mkQ.toAddMonoidHom) Q.mkQ_surjective
  haveI : Module.Finite ℚ V := finite_rationalized (A ⧸ Q)
  let g (i : I) : Rationalized (D i) →ₗ[ℚ] V :=
    (Q.mkQ.comp (e i).toIntLinearMap).baseChange ℚ
  obtain ⟨f, hf⟩ := exists_common_coordinates (fun i => LinearMap.range (g i)) d
    (fun i => by
      haveI : Module.Finite ℚ (Rationalized (D i)) := finite_rationalized (D i)
      exact (g i).finrank_range_le.trans (hRank i))
  let φ := f.toAddMonoidHom.comp ((rationalize (A ⧸ Q)).comp Q.mkQ.toAddMonoidHom)
  obtain ⟨m, hm, Φ, hΦ⟩ := exists_integral_scaling φ
  refine ⟨Φ, ?_, ?_⟩
  · intro a ha
    have ha' : Q.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr ha
    funext j
    apply Int.cast_injective (α := ℚ)
    rw [hΦ]
    change (m : ℚ) * f (rationalize (A ⧸ Q) (Q.mkQ a)) j = 0
    simp [ha']
  · intro i v hv
    let q := rationalize (A ⧸ Q) (Q.mkQ (e i v))
    have hq : q ∈ LinearMap.range (g i) := by
      refine ⟨rationalize (D i) v, ?_⟩
      exact baseChange_rationalize (Q.mkQ.comp (e i).toIntLinearMap) v
    have hφ : f q = f 0 := by
      rw [map_zero]
      funext j
      have h := hΦ (e i v) j
      rw [hv] at h
      change (0 : ℚ) = (m : ℚ) * f q j at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hm.ne')
    have hzero : q = 0 := hf i hq (Submodule.zero_mem _) hφ
    obtain ⟨n, hn, hz⟩ := (rationalize_eq_zero_iff _).mp hzero
    refine ⟨n, hn, (Submodule.Quotient.mk_eq_zero Q).mp ?_⟩
    rw [← Q.mkQ_apply, map_nsmul]
    exact hz

private theorem flat_MetabelianProof_CutIntegral_finite_fiber_of_finite_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) [Finite f.ker] (b : B) :
    {x | f x = b}.Finite := by
  rcases ({x | f x = b} : Set A).eq_empty_or_nonempty with hE | ⟨x, hx⟩
  · rw [hE]
    exact Set.finite_empty
  · refine (Set.finite_range (fun y : f.ker => x + (y : A))).subset ?_
    intro z hz
    have hK : z - x ∈ f.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hz, hx, sub_self]
    refine ⟨⟨z - x, hK⟩, ?_⟩
    change x + (z - x) = z
    abel

/-- When an integer coordinate map has torsion kernel modulo `H`, only
finitely many cosets modulo `H` meet each bounded coordinate box. -/
theorem exists_coordinate_box_representatives {A I : Type*} [AddCommGroup A]
    [AddGroup.FG A] [Finite I] (f : A →+ (I → ℤ)) (H : AddSubgroup A)
    (hKill : ∀ a ∈ H, f a = 0)
    (hTorsion : ∀ a, f a = 0 → ∃ n : ℕ, 0 < n ∧ n • a ∈ H)
    (M : ℕ) :
    ∃ V : Finset A, ∀ x, (∀ i, |f x i| ≤ (M : ℤ)) →
      ∃ y ∈ V, x - y ∈ H := by
  classical
  let Q := H.toIntSubmodule
  let g := Q.liftQ f.toIntLinearMap
    (fun _ h => LinearMap.mem_ker.mpr (hKill _ h))
  haveI : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  haveI : Module.Finite ℤ (A ⧸ Q) := Module.Finite.of_surjective Q.mkQ Q.mkQ_surjective
  haveI : Module.Finite ℤ g.ker := inferInstance
  haveI : Finite g.ker := Module.finite_of_fg_torsion g.ker (by
    intro s
    obtain ⟨x, hx⟩ := Q.mkQ_surjective s.val
    have hfx : f x = 0 := by
      have h := LinearMap.mem_ker.mp s.property
      rw [← hx] at h
      exact h
    obtain ⟨n, hn, hxn⟩ := hTorsion x hfx
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn'⟩, ?_⟩
    apply Subtype.ext
    have hzero : Q.mkQ (n • x) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hxn
    rw [map_nsmul, hx] at hzero
    simpa [natCast_zsmul] using hzero)
  let B : Set (I → ℤ) := {v | ∀ i, v i ∈ Set.Icc (-(M : ℤ)) (M : ℤ)}
  have hB : B.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  let S : Set (A ⧸ Q) := ⋃ b ∈ B, {x | g x = b}
  have hS : S.Finite := hB.biUnion (fun b _ => flat_MetabelianProof_CutIntegral_finite_fiber_of_finite_ker g b)
  choose c hc using Q.mkQ_surjective
  refine ⟨hS.toFinset.image c, ?_⟩
  intro x hx
  have hfB : g (Q.mkQ x) ∈ B := fun i => abs_le.mp (hx i)
  have hs : Q.mkQ x ∈ S :=
    Set.mem_iUnion.mpr ⟨g (Q.mkQ x), Set.mem_iUnion.mpr ⟨hfB, rfl⟩⟩
  refine ⟨c (Q.mkQ x), Finset.mem_image_of_mem c (hS.mem_toFinset.mpr hs), ?_⟩
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  rw [← Q.mkQ_apply, map_sub, hc, sub_self]

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutDistances -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite

variable {G H X I : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X]
  [MeasurableSpace X] [MeasurableEq X] [Countable G] [Countable H]
  [MeasurableConstSMul G X] [MeasurableConstSMul H X]

theorem localCoord_close {B : Finset H} {hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {N r E : ℕ} {Z : Set X} {φ : X → H →* Multiplicative (I → ℤ)}
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart B N (φ z) z)
    (hr : r ≤ 2 * N)
    (hBound : ∀ u, IsWord B r u → ∀ i, |(φ z u).toAdd i| ≤ (E : ℤ))
    (hx : x ∈ (wordNear (X := X) B hInv).ball z (4 * N))
    (hy : y ∈ (wordNear (X := X) B hInv).ball z (4 * N))
    (hxy : (wordNear (X := X) B hInv).near r x y) :
    Close E (localCoord B N Z φ z x) (localCoord B N Z φ z y) := by
  obtain ⟨g, hg, he⟩ := wordNear_near_iff.mp hxy
  apply close_symm
  intro i
  have h := localCoord_move hInv hzZ hz ((wordNear_near_iff (hInv := hInv)).mp hx)
    ((wordNear_near_iff (hInv := hInv)).mp hy) (word_mono (fun _ h => h) hr hg) he
  have heq := congrFun h i
  change localCoord B N Z φ z y i - localCoord B N Z φ z x i = (φ z g).toAdd i at heq
  rw [heq]
  exact hBound g hg i

theorem localCoord_conjugate_move {B : Finset G} {C : Finset H}
    {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B} {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C}
    {N r : ℕ} {Z : Set X} {φ : X → H →* Multiplicative (I → ℤ)}
    {act : X → X} {e : G →* H}
    (hWords : ∀ g ∈ B, e g ∈ C) (hAction : ∀ (g : G) (x : X), e g • act x = act (g • x))
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart C N (φ z) z)
    (hr : r ≤ 2 * N)
    (hx : act x ∈ (wordNear (X := X) C hC).ball z (4 * N))
    (hy : act y ∈ (wordNear (X := X) C hC).ball z (4 * N))
    (hxy : (wordNear (X := X) B hB).near r x y) :
    ∃ g : G, IsWord B r g ∧ g • x = y ∧
      localCoord C N Z φ z (act y) - localCoord C N Z φ z (act x) = (φ z (e g)).toAdd := by
  obtain ⟨g, hg, rfl⟩ := wordNear_near_iff.mp hxy
  have hw := word_map e hWords (word_mono (fun _ h => h) hr hg)
  exact ⟨g, hg, rfl, localCoord_move hC hzZ hz ((wordNear_near_iff (hInv := hC)).mp hx)
    ((wordNear_near_iff (hInv := hC)).mp hy) hw (hAction g x)⟩

theorem localCoord_comp {B : Finset G} {C : Finset H}
    {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B} {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C}
    {N r : ℕ} {Z : Set X} {φ : X → H →* Multiplicative (I → ℤ)} {e : G →* H}
    (hWord : ∀ g ∈ B, e g ∈ C) (hAction : ∀ (g : G) (x : X), e g • x = g • x)
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart C N (φ z) z) (hr : r ≤ 2 * N)
    (hPath : (wordNear (X := X) B hB).comp r
      ((wordNear (X := X) C hC).ball z (4 * N)) x y) :
    ∃ g : G, g • x = y ∧ localCoord C N Z φ z y - localCoord C N Z φ z x =
      (φ z (e g)).toAdd := by
  rcases hPath with ⟨_, h⟩
  induction h with
  | refl => exact ⟨1, one_smul G x, by rw [map_one, map_one]; exact sub_self _⟩
  | @tail v w _ hvw ih =>
    obtain ⟨g, hg, hφg⟩ := ih
    obtain ⟨d, _, hd, hφd⟩ := localCoord_conjugate_move (act := id) hWord hAction
      hzZ hz hr hvw.1 hvw.2.1 hvw.2.2
    simp only [id_eq] at hφd
    refine ⟨d * g, by rw [mul_smul, hg, hd], ?_⟩
    rw [map_mul, map_mul]
    change localCoord C N Z φ z w - localCoord C N Z φ z x =
      (φ z (e d)).toAdd + (φ z (e g)).toAdd
    rw [← hφd, ← hφg]
    abel

section Inverse

variable {A : Type*} [CommGroup A] [Group.FG A] [MulAction A X] [Countable A]
  [MeasurableConstSMul A X]

theorem exists_inverse_word_bound [Finite I] {B : Finset A}
    (hB : ∀ ⦃u⦄, u ∈ B → u⁻¹ ∈ B)
    (hGen : Subgroup.closure (B : Set A) = ⊤)
    (ψ : A →* Multiplicative (I → ℤ)) (K : Subgroup A)
    (hKill : ∀ g ∈ K, ψ g = 1)
    (hTorsion : ∀ g, ψ g = 1 → ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K)
    (M : ℕ) :
    ∃ C : ℕ, ∀ (x : X), K ≤ MulAction.stabilizer A x → ∀ g : A,
      (∀ i, |(ψ g).toAdd i| ≤ (M : ℤ)) →
      (wordNear (X := X) B hB).near C x (g • x) := by
  classical
  let ψ' : Additive A →+ (I → ℤ) := {
    toFun := fun a => (ψ a.toMul).toAdd
    map_zero' := by change (ψ 1).toAdd = 0; rw [map_one]; rfl
    map_add' := fun a b => by change (ψ (a.toMul * b.toMul)).toAdd = _; rw [map_mul]; rfl }
  have hKill' : ∀ g ∈ K.toAddSubgroup, ψ' g = 0 := by
    intro g hg
    change (ψ g.toMul).toAdd = 0
    rw [hKill g.toMul hg]
    rfl
  have hTorsion' : ∀ g, ψ' g = 0 → ∃ n : ℕ, 0 < n ∧ n • g ∈ K.toAddSubgroup := by
    intro g hg
    have he : ψ g.toMul = 1 := congrArg Multiplicative.ofAdd hg
    exact hTorsion _ he
  obtain ⟨V, hV⟩ := exists_coordinate_box_representatives ψ' K.toAddSubgroup hKill' hTorsion' M
  have hex (g : Additive A) : ∃ r, IsWord B r g.toMul :=
    (exists_isWord_iff_mem_closure hB _).mpr (hGen ▸ Subgroup.mem_top _)
  let C := V.sup (fun g => (hex g).choose)
  refine ⟨C, fun x hx g hg => ?_⟩
  obtain ⟨u, hu, hdiff⟩ := hV (Additive.ofMul g) hg
  have hle : (hex u).choose ≤ C := Finset.le_sup (f := fun g => (hex g).choose) hu
  have hw : IsWord B C u.toMul :=
    word_mono (fun _ h => h) hle (hex u).choose_spec
  change g / u.toMul ∈ K at hdiff
  rw [div_eq_mul_inv] at hdiff
  have hfix : (g * u.toMul⁻¹) • x = x := hx hdiff
  have he : u.toMul • x = g • x := by
    have hh := congrArg (u.toMul • ·) hfix
    rw [← mul_smul, mul_left_comm, mul_inv_cancel, mul_one] at hh
    exact hh.symm
  exact wordNear_near_iff.mpr ⟨u.toMul, hw, he⟩

end Inverse

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutStabilizers -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord

variable {H X : Type*} [CommGroup H] [MulAction H X]

/-- The fixing words visible at the current threshold. -/
noncomputable def fixingWords (B : Finset H) (T : ℕ) (x : X) : Finset H := by
  classical
  exact (ball B T).filter (fun g => g • x = x)

theorem mem_fixingWords {B : Finset H} {T : ℕ} {x : X} {g : H} :
    g ∈ fixingWords B T x ↔ IsWord B T g ∧ g • x = x := by
  classical
  simp only [fixingWords, Finset.mem_filter, mem_ball]

theorem fixingWords_subset_ball (B : Finset H) (T : ℕ) (x : X) :
    fixingWords B T x ⊆ ball B T := by
  intro g hg
  exact (mem_ball _ _ _).mpr (mem_fixingWords.mp hg).1

theorem fixingWords_mono (B : Finset H) {T T' : ℕ} (hle : T ≤ T') (x : X) :
    fixingWords B T x ⊆ fixingWords B T' x := by
  intro g hg
  obtain ⟨hw, he⟩ := mem_fixingWords.mp hg
  exact mem_fixingWords.mpr ⟨word_mono (fun _ h => h) hle hw, he⟩

theorem fixingWords_smul (B : Finset H) (T : ℕ) (h : H) (x : X) :
    fixingWords B T (h • x) = fixingWords B T x := by
  ext u
  have he : u • (h • x) = h • (u • x) := by rw [← mul_smul, mul_comm, mul_smul]
  simp only [mem_fixingWords, he, smul_left_cancel_iff]

def visibleStabilizer (B : Finset H) (T : ℕ) (x : X) : Subgroup H :=
  Subgroup.closure (fixingWords B T x : Set H)

theorem visibleStabilizer_le_stabilizer (B : Finset H) (T : ℕ) (x : X) :
    visibleStabilizer B T x ≤ MulAction.stabilizer H x := by
  unfold visibleStabilizer
  apply (Subgroup.closure_le (MulAction.stabilizer H x)).mpr
  exact fun _ hg => (mem_fixingWords.mp hg).2

theorem visibleStabilizer_mono (B : Finset H) {T T' : ℕ} (hTT : T ≤ T') (x : X) :
    visibleStabilizer B T x ≤ visibleStabilizer B T' x :=
  Subgroup.closure_mono (fixingWords_mono B hTT x)

/-- The rational span records the isolator of the currently visible group. -/
noncomputable def stabilizerSpan (B : Finset H) (T : ℕ) (x : X) :
    Submodule ℚ (Rationalized (Additive H)) :=
  Submodule.span ℚ (rationalize (Additive H) '' (visibleStabilizer B T x).toAddSubgroup)

theorem mem_stabilizerSpan_iff {B : Finset H} {T : ℕ} {x : X} {g : H} :
    rationalize (Additive H) (Additive.ofMul g) ∈ stabilizerSpan B T x ↔
      ∃ n : ℕ, 0 < n ∧ g ^ n ∈ visibleStabilizer B T x :=
  rationalize_mem_span_iff (visibleStabilizer B T x).toAddSubgroup (Additive.ofMul g)

theorem stabilizerSpan_mono (B : Finset H) {T T' : ℕ} (hTT : T ≤ T') (x : X) :
    stabilizerSpan B T x ≤ stabilizerSpan B T' x :=
  Submodule.span_mono (Set.image_mono (visibleStabilizer_mono B hTT x))

/-- Every fixing word up to the next threshold is in the current isolator. -/
def WithinIsolator (B : Finset H) (T T' : ℕ) (x : X) : Prop :=
  ∀ g ∈ fixingWords B T' x, rationalize (Additive H) (Additive.ofMul g) ∈
    stabilizerSpan B T x

theorem withinIsolator_smul (B : Finset H) (T T' : ℕ) (h : H) (x : X) :
    WithinIsolator B T T' (h • x) ↔ WithinIsolator B T T' x := by
  have he : visibleStabilizer B T (h • x) = visibleStabilizer B T x := by
    unfold visibleStabilizer
    rw [fixingWords_smul]
  unfold WithinIsolator stabilizerSpan
  rw [fixingWords_smul, he]

theorem stabilizerSpan_lt_of_not_withinIsolator {B : Finset H} {T T' : ℕ} {x : X}
    (hTT : T ≤ T') (h : ¬ WithinIsolator B T T' x) :
    stabilizerSpan B T x < stabilizerSpan B T' x := by
  refine lt_of_le_not_ge (stabilizerSpan_mono B hTT x) ?_
  intro hle
  apply h
  intro g hg
  have hMem : g ∈ visibleStabilizer B T' x := Subgroup.subset_closure hg
  exact hle (Submodule.subset_span ⟨Additive.ofMul g, hMem, rfl⟩)

theorem rank_strict_of_not_withinIsolator [Group.FG H]
    {B : Finset H} {T T' : ℕ} {x : X} (hTT : T ≤ T') (h : ¬ WithinIsolator B T T' x) :
    Module.finrank ℚ (stabilizerSpan B T x) < Module.finrank ℚ (stabilizerSpan B T' x) := by
  haveI : AddGroup.FG (Additive H) := inferInstance
  haveI : Module.Finite ℚ (Rationalized (Additive H)) := finite_rationalized (Additive H)
  exact Submodule.finrank_lt_finrank_of_lt (stabilizerSpan_lt_of_not_withinIsolator hTT h)

variable [Countable H] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul H X]

theorem measurableSet_mem_fixingWords (B : Finset H) (T : ℕ) (g : H) :
    MeasurableSet {x : X | g ∈ fixingWords B T x} := by
  simp only [mem_fixingWords]
  exact (MeasurableSet.const _).inter (measurableSet_eq_fun (measurable_const_smul g) measurable_id)

theorem measurableSet_fixingWords_eq (B : Finset H) (T : ℕ) (C : Finset H) :
    MeasurableSet {x : X | fixingWords B T x = C} := by
  have he : {x : X | fixingWords B T x = C} =
      ⋂ g : H, {x : X | g ∈ fixingWords B T x ↔ g ∈ C} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact Finset.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro g
  by_cases hg : g ∈ C
  · simpa [hg] using measurableSet_mem_fixingWords (X := X) B T g
  · have hh := (measurableSet_mem_fixingWords (X := X) B T g).compl
    change MeasurableSet {x : X | g ∉ fixingWords B T x} at hh
    simpa only [hg, iff_false] using hh

theorem measurable_fixingWords (B : Finset H) (T : ℕ) [MeasurableSpace (Finset H)] :
    Measurable (fixingWords B T : X → Finset H) :=
  measurable_to_countable' (measurableSet_fixingWords_eq B T)

theorem measurableSet_withinIsolator (B : Finset H) (T T' : ℕ) :
    MeasurableSet {x : X | WithinIsolator B T T' x} := by
  classical
  let F (CC : Finset H × Finset H) : Prop :=
    ∀ g ∈ CC.2, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ Subgroup.closure (CC.1 : Set H)
  have he : {x : X | WithinIsolator B T T' x} = ⋃ CC : Finset H × Finset H,
      {x : X | fixingWords B T x = CC.1 ∧ fixingWords B T' x = CC.2 ∧ F CC} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨(fixingWords B T x, fixingWords B T' x), rfl, rfl,
        fun g hg => mem_stabilizerSpan_iff.mp (h g hg)⟩
    · rintro ⟨⟨C, C'⟩, hC, hC', h⟩
      simp only at hC hC'
      subst C
      subst C'
      exact fun g hg => mem_stabilizerSpan_iff.mpr (h g hg)
  rw [he]
  exact MeasurableSet.iUnion fun CC => (measurableSet_fixingWords_eq B T CC.1).inter
    ((measurableSet_fixingWords_eq B T' CC.2).inter (MeasurableSet.const _))

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutChartBounds -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite

variable {D H X J : Type*} [CommGroup D] [CommGroup H] [Group.FG D] [Group.FG H]
  [Countable D] [Countable H] [MulAction D X] [MulAction H X] [MeasurableSpace X]
  [MeasurableEq X] [MeasurableConstSMul D X] [MeasurableConstSMul H X] [Fintype J]

theorem exists_multiplicative_coordinates (e : J → D →* H) (K : Subgroup H) :
    ∃ φ : H →* Multiplicative (Fin (abelianRank D) → ℤ),
      (∀ h ∈ K, φ h = 1) ∧ ∀ j g, φ (e j g) = 1 →
        ∃ n : ℕ, 0 < n ∧ (e j g) ^ n ∈ K := by
  let e' (j : J) : Additive D →+ Additive H := {
    toFun := fun g => Additive.ofMul (e j g.toMul)
    map_zero' := by change Additive.ofMul (e j 1) = 0; rw [map_one]; rfl
    map_add' := fun a b => by
      change Additive.ofMul (e j (a.toMul * b.toMul)) = _
      rw [map_mul]
      rfl }
  have hRank (j : J) : Module.finrank ℚ (Rationalized (Additive D)) ≤ abelianRank D :=
    le_of_eq (finrank_rationalized_eq_abelianRank D)
  obtain ⟨φ', hk, ht⟩ := exists_integral_coordinates (fun _ : J => Additive D) e'
    K.toAddSubgroup (abelianRank D) hRank
  let φ : H →* Multiplicative (Fin (abelianRank D) → ℤ) := {
    toFun := fun h => Multiplicative.ofAdd (φ' (Additive.ofMul h))
    map_one' := by change Multiplicative.ofAdd (φ' 0) = 1; rw [map_zero]; rfl
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (φ' (Additive.ofMul x + Additive.ofMul y)) = _
      rw [map_add]; rfl }
  refine ⟨φ, ?_, ?_⟩
  · intro g hg
    change Multiplicative.ofAdd (φ' (Additive.ofMul g)) = 1
    have hzero := hk (Additive.ofMul g) hg
    rw [hzero]
    rfl
  · intro j g hg
    have hz := congrArg Multiplicative.toAdd hg
    exact ht j (Additive.ofMul g) hz

/-- All coordinate estimates for one stabilizer threshold can be chosen
before fixing the chart radius. -/
theorem exists_uniform_chart_bounds
    (B : Finset D) (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hGen : Subgroup.closure (B : Set D) = ⊤)
    (C : Finset H) (T : ℕ) (e : J → D →* H) :
    ∃ φ : X → H →* Multiplicative (Fin (abelianRank D) → ℤ), ∃ F M : ℕ → ℕ,
      (∀ u, Measurable fun z => (φ z u).toAdd) ∧
      (∀ z u r, IsWord C r u → ∀ i, |(φ z u).toAdd i| ≤ (F r : ℤ)) ∧
      (∀ z N, WithinIsolator C T (10 * N) z → GoodChart C N (φ z) z) ∧
      ∀ z j (m : ℕ) x, (visibleStabilizer C T z).comap (e j) ≤ MulAction.stabilizer D x →
        ∀ g : D, (∀ i, |(φ z (e j g)).toAdd i| ≤ (m : ℤ)) →
          (wordNear (X := X) B hB).near (M m) x (g • x) := by
  classical
  let W := (ball C T).powerset
  let K (U : Finset H) := Subgroup.closure (U : Set H)
  choose φ hKill hTorsion using fun U : Finset H => exists_multiplicative_coordinates e (K U)
  let ψ (z : X) := φ (fixingWords C T z)
  have hW (z : X) : fixingWords C T z ∈ W :=
    Finset.mem_powerset.mpr (fixingWords_subset_ball C T z)
  let P (r : ℕ) := (W ×ˢ ball C r) ×ˢ (Finset.univ : Finset (Fin (abelianRank D)))
  let f (Ui : (Finset H × H) × Fin (abelianRank D)) :=
    ((φ Ui.1.1 Ui.1.2).toAdd Ui.2).natAbs
  let F (r : ℕ) := (P r).sup f
  have hBound (U : Finset H) (j : J) (m : ℕ) :
      ∃ b : ℕ, ∀ (x : X), (K U).comap (e j) ≤ MulAction.stabilizer D x →
        ∀ g, (∀ i, |(φ U (e j g)).toAdd i| ≤ (m : ℤ)) →
          (wordNear (X := X) B hB).near b x (g • x) := by
    apply exists_inverse_word_bound hB hGen ((φ U).comp (e j)) ((K U).comap (e j))
    · exact fun g hg => hKill U _ hg
    · intro g hg
      obtain ⟨n, hn, hgn⟩ := hTorsion U j g hg
      refine ⟨n, hn, ?_⟩
      change e j (g ^ n) ∈ K U
      rwa [map_pow]
  choose bounds hbounds using hBound
  let M (m : ℕ) := (W ×ˢ (Finset.univ : Finset J)).sup (fun Uj => bounds Uj.1 Uj.2 m)
  refine ⟨ψ, F, M, ?_, ?_, ?_, ?_⟩
  · intro u V hV
    have he : (fun z => (ψ z u).toAdd) ⁻¹' V = ⋃ U : Finset H,
        {z : X | fixingWords C T z = U ∧ (φ U u).toAdd ∈ V} := by
      ext z
      simp [ψ]
    rw [he]
    exact MeasurableSet.iUnion fun U => (measurableSet_fixingWords_eq C T U).inter
      (MeasurableSet.const _)
  · intro z u r hu i
    have hMem : ((fixingWords C T z, u), i) ∈ P r :=
      Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hW z, (mem_ball _ _ _).mpr hu⟩, Finset.mem_univ _⟩
    have hle := Finset.le_sup (f := f) hMem
    change ((ψ z u).toAdd i).natAbs ≤ F r at hle
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  · intro z N hN u hu he
    obtain ⟨n, hn, huK⟩ := mem_stabilizerSpan_iff.mp (hN u (mem_fixingWords.mpr ⟨hu, he⟩))
    have hPow := hKill (fixingWords C T z) (u ^ n) huK
    rw [map_pow] at hPow
    change ψ z u = 1
    apply Multiplicative.toAdd.injective
    funext i
    have hZero := congrFun (congrArg Multiplicative.toAdd hPow) i
    change n • ((ψ z u).toAdd i) = 0 at hZero
    rw [nsmul_eq_mul] at hZero
    exact (mul_eq_zero.mp hZero).resolve_left (by exact_mod_cast hn.ne')
  · intro z j m x hStab g hg
    have hMem : (fixingWords C T z, j) ∈ W ×ˢ (Finset.univ : Finset J) :=
      Finset.mem_product.mpr ⟨hW z, Finset.mem_univ j⟩
    have hUp : bounds (fixingWords C T z) j m ≤ M m :=
      Finset.le_sup (f := fun Uj => bounds Uj.1 Uj.2 m) hMem
    exact (wordNear (X := X) B hB).mono hUp (hbounds _ _ _ _ hStab _ hg)

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutCross -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite

variable {G X I J : Type*} [Group G] [Countable G] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]
  {H D : Subgroup G} {B : Finset D} {C : Finset H}
  {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B} {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C}

/-- Compare two translated walls using the two center separation conditions
and repair moves for the pairs of labels that preserve an abelian orbit. -/
theorem cross_estimate {N R E : ℕ} {Y Z : Set X}
    {φ : X → H →* Multiplicative (I → ℤ)}
    (s : J → G) (e : J → D →* H) (good : J → J → Prop)
    (hWord : ∀ j d, d ∈ B → e j d ∈ C)
    (hConj : ∀ j (d : D), ((e j d : H) : G) = s j * (d : G) * (s j)⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y,
      ∃ b : H, IsWord C 1 b ∧ b • x = (s j * (s i)⁻¹) • x)
    (hSep : ∀ z ∈ Z, ∀ z' ∈ Z, (wordNear (X := X) C hC).near (6 * N) z z' → z = z')
    (hCrossSep : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ i j, ¬good i j →
      ∀ u v : H, IsWord C (3 * N) u → IsWord C (3 * N) v →
      ((v : G) * (s j * (s i)⁻¹) * (u : G)) • z ≠ z')
    (hGood : ∀ z ∈ Z, GoodChart C N (φ z) z)
    (hForward : ∀ z ∈ Z, ∀ u, IsWord C (R + 1) u → ∀ k, |(φ z u).toAdd k| ≤ (E : ℤ))
    (hSmall : R + 1 ≤ N)
    {i j : J} {x y z z' : X} (hz : z ∈ Z) (hz' : z' ∈ Z)
    (hx : s i • x ∈ (wordNear (X := X) C hC).ball z (2 * N))
    (hy : s j • y ∈ (wordNear (X := X) C hC).ball z' (2 * N))
    (hxY : s i • x ∈ Y) (hxy : (wordNear (X := X) B hB).near R x y) :
    z = z' ∧ Close E (localCoord C N Z φ z (s i • x)) (localCoord C N Z φ z' (s j • y)) := by
  obtain ⟨d, hd, rfl⟩ := (wordNear_near_iff (hInv := hB)).mp hxy
  have hConjAct (l : J) (w : X) : e l d • (s l • w) = s l • (d • w) := by
    change ((e l d : H) : G) • ((s l) • w) = s l • ((d : G) • w)
    rw [hConj, ← mul_smul, inv_mul_cancel_right, mul_smul]
  have hBase (w : X) : (s j * (s i)⁻¹) • (s i • w) = s j • w := by
    rw [mul_smul, inv_smul_smul]
  have hGoodPair : good i j := by
    by_contra hBad
    obtain ⟨u, hu, heu⟩ := (wordNear_near_iff (hInv := hC)).mp hx
    obtain ⟨v, hv, hev⟩ := (wordNear_near_iff (hInv := hC)).mp hy
    have hw := word_mul (word_map (e i) (hWord i) hd) hu
    have hw' := word_mono (fun _ h => h) (show R + 2 * N ≤ 3 * N by omega) hw
    have hv' := word_mono (fun _ h => h) (show 2 * N ≤ 3 * N by omega) (word_inv hC hv)
    apply hCrossSep z hz z' hz' i j hBad (e i d * u) v⁻¹ hw' hv'
    change (↑(v⁻¹) * (s j * (s i)⁻¹) * ↑(e i d * u) : G) • z = z'
    rw [mul_smul, mul_smul]
    change v⁻¹ • ((s j * (s i)⁻¹) • ((e i d * u) • z)) = z'
    have hInner : (e i d * u) • z = s i • (d • x) := by rw [mul_smul, heu, hConjAct]
    rw [hInner, hBase, ← hev, inv_smul_smul]
  obtain ⟨b, hb, heb⟩ := hRepair i j hGoodPair _ hxY
  have hStep : (wordNear (X := X) C hC).near (R + 1) (s i • x) (s j • (d • x)) := by
    apply (wordNear_near_iff (hInv := hC)).mpr
    exact ⟨e j d * b, word_mul (word_map (e j) (hWord j) hd) hb,
      by rw [mul_smul, heb, hBase, hConjAct]⟩
  have hDist := (wordNear (X := X) C hC).triangle
    ((wordNear (X := X) C hC).triangle hx hStep) ((wordNear (X := X) C hC).symm _ hy)
  have hEq := hSep _ hz _ hz' ((wordNear (X := X) C hC).mono (by omega) hDist)
  subst z'
  exact ⟨rfl, localCoord_close hz (hGood _ hz) (by omega) (hForward _ hz)
    ((wordNear (X := X) C hC).mono (by omega) hx)
    ((wordNear (X := X) C hC).mono (by omega) hy) hStep⟩

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutProcessColor -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  {D H : Subgroup G} [IsMulCommutative H] [IsMulCommutative D]
  {Bd : Finset D} {Bh : Finset H}
  {hBd : ∀ ⦃g⦄, g ∈ Bd → g⁻¹ ∈ Bd} {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}

/-- The constants for a color step depend on the previous diameter bound and
the coordinate estimates. They can be evaluated before choosing the radius. -/
def stepSide (a B : ℕ) (forward : ℕ → ℕ) :=
  2 * forward (B + 2 * a) + forward (B + 2 * a + 1) + 1

def stepInverse (a B : ℕ) (forward inverse : ℕ → ℕ) :=
  inverse (stepSide a B forward + 2 * forward (B + 2 * a))

def stepDiameter (a B s : ℕ) (forward inverse : ℕ → ℕ) :=
  max B (s * (stepInverse a B forward inverse + (B + 2 * a)) + 2 * (a + B))

def stepRadius (a B s : ℕ) (forward inverse : ℕ → ℕ) :=
  let R := B + 2 * a
  let C := stepInverse a B forward inverse
  max (R + 1) (max (C + a) (2 * (s * (C + R) + R)))

theorem process_color
    {S : Finset G} {Y Z : Set X} {A : Set G} {N T a B : ℕ}
    (F : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hZ : MeasurableSet Z) (hHA : (H : Set G) ⊆ A)
    (e : S → D →* H) (good : S → S → Prop)
    (hWord : ∀ j g, g ∈ Bd → e j g ∈ Bh)
    (hConj : ∀ (j : S) (g : D), ((e j g : H) : G) = j.val * g.val * j.val⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y, ∃ b : H, IsWord Bh 1 b ∧
      b • x = ((j.val : G) * (i.val : G)⁻¹) • x)
    (hSep : ∀ z ∈ Z, ∀ z' ∈ Z, (wordNear (X := X) Bh hBh).near (6 * N) z z' → z = z')
    (hCrossSep : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ i j, ¬good i j →
      ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
      ((v : G) * (j.val * i.val⁻¹) * (u : G)) • z ≠ z')
    (φ : X → H →* Multiplicative (Fin (abelianRank D) → ℤ))
    (forward inverse : ℕ → ℕ)
    (hφ : ∀ u, Measurable (fun z => (φ z u).toAdd))
    (hFor : ∀ z u r, IsWord Bh r u → ∀ i, |(φ z u).toAdd i| ≤ (forward r : ℤ))
    (hGood : ∀ z ∈ Z, GoodChart Bh N (φ z) z)
    (hInv : ∀ z j (m : ℕ) x, (visibleStabilizer Bh T z).comap (e j) ≤ MulAction.stabilizer D x →
      ∀ g : D, (∀ i, |(φ z (e j g)).toAdd i| ≤ (m : ℤ)) →
        (wordNear (X := X) Bd hBd).near (inverse m) x (g • x))
    (hN : stepRadius a B S.card forward inverse ≤ N) :
    ∃ F' : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2)
        (stepDiameter a B S.card forward inverse),
      (∀ j, (F.families j).support ⊆ (F'.families j).support) ∧
      F'.Protects (⋃ z ∈ Z, (wordNear (X := X) Bh hBh).ball z N)
        (stepInverse a B forward inverse) := by
  classical
  let P := wordNear (X := X) Bh hBh
  let W := wordNear (X := X) Bd hBd
  let idS : S := ⟨1, hS1⟩
  let R := B + 2 * a
  let p := stepSide a B forward
  let C := stepInverse a B forward inverse
  have hR : R + 1 ≤ N := (le_max_left _ _).trans hN
  have hC : C + a ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hC' : 2 * (S.card * (C + R) + R) ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let coord := localCoord Bh N Z φ
  have hComm (j : S) (g : D) (x : X) : e j g • (j.val • x) = j.val • (g • x) := by
    change ((e j g : H) : G) • (j.val • x) = j.val • (g.val • x)
    rw [hConj, ← mul_smul, inv_mul_cancel_right, mul_smul]
  have hId (g : D) (x : X) : e idS g • x = g • x := by
    have h := hComm idS g x
    simpa only [idS, one_smul] using h
  have hDP {r : ℕ} {x y : X} (hxy : W.near r x y) : P.near r x y := by
    obtain ⟨g, hg, rfl⟩ := (wordNear_near_iff (hInv := hBd)).mp hxy
    exact (wordNear_near_iff (hInv := hBh)).mpr ⟨e idS g, word_map (e idS) (hWord idS) hg, hId _ _⟩
  have hStab (j : S) {z x : X} (hx : j.val • x ∈ P.ball z (4 * N)) :
      (visibleStabilizer Bh T z).comap (e j) ≤ MulAction.stabilizer D x := by
    obtain ⟨u, _, hu⟩ := (wordNear_near_iff (hInv := hBh)).mp hx
    intro g hg
    have he : e j g • z = z := visibleStabilizer_le_stabilizer Bh T z hg
    have he' : e j g • (j.val • x) = j.val • x := by rw [← hu, ← mul_smul, mul_comm, mul_smul, he]
    rw [hComm] at he'
    change g • x = x
    simpa only [smul_left_cancel_iff] using he'
  let L := (ball Bh (4 * N)).image (fun g : H => (g : G))
  have hL (g : G) (hg : g ∈ L) : g ∈ A := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hg
    exact hHA u.property
  have hCenter {z x : X} (hx : P.near (2 * N) z x) : moveRel (univ : Set G) x z := by
    obtain ⟨u, _, rfl⟩ := (wordNear_near_iff (hInv := hBh)).mp hx
    exact ⟨(u.val)⁻¹, mem_univ _, inv_smul_smul u.val z⟩
  have hLMove {x y : X} (h : P.near (4 * N) x y) : moveRel (L : Set G) x y := by
    obtain ⟨u, hu, he⟩ := h
    exact ⟨u.val, Finset.mem_image_of_mem _ hu, he⟩
  have hMove {z x y : X} (hz : z ∈ Z) (hx : x ∈ P.ball z (4 * N)) (hy : y ∈ P.ball z (4 * N))
      (hxy : W.near R x y) : Close (forward R) (coord z x) (coord z y) :=
    localCoord_close hz (hGood z hz) (by omega) (fun u hu => hFor z u R hu) hx hy (hDP hxy)
  have hCross {i j : S} {x y z z' : X} (hz : z ∈ Z) (hz' : z' ∈ Z)
      (hx : i.val • x ∈ P.ball z (2 * N)) (hy : j.val • y ∈ P.ball z' (2 * N))
      (hxY : i.val • x ∈ Y) (_ : j.val • y ∈ Y) (hxy : W.near R x y) :
      z = z' ∧ Close (forward (R + 1)) (coord z (i.val • x)) (coord z' (j.val • y)) :=
    cross_estimate (fun s : S => s.val) e good hWord hConj hRepair hSep hCrossSep hGood
      (fun z _ u hu => hFor z u (R + 1) hu) hR hz hz' hx hy hxY hxy
  have hLocal {j : S} {x y z : X} (hz : z ∈ Z)
      (hx : j.val • x ∈ P.ball z (2 * N)) (hy : j.val • y ∈ P.ball z (2 * N))
      (hClose : Close (p + 2 * forward R) (coord z (j.val • x)) (coord z (j.val • y)))
      (hxy : W.near N x y) : W.near C x y := by
    have hx' : j.val • x ∈ P.ball z (4 * N) := P.mono (by omega) hx
    obtain ⟨g, _, rfl, hDiff⟩ := localCoord_conjugate_move (act := (j.val • ·))
      (hWord j) (hComm j) hz (hGood z hz) (by omega) hx' (P.mono (by omega) hy) hxy
    apply hInv z j _ x (hStab j hx') g
    intro i
    rw [← congrFun hDiff i]
    exact (close_symm hClose) i
  have hInternal {z x y : X} (hz : z ∈ Z) (hxy : W.comp a (P.ball z (2 * N)) x y)
      (hClose : Close (p + 2 * forward R) (coord z x) (coord z y)) : W.near C x y := by
    have hxy' : W.comp a (P.ball z (4 * N)) x y :=
      W.comp_mono (fun _ h => P.mono (by omega) h) le_rfl hxy
    have hx : idS.val • x ∈ P.ball z (4 * N) := by
      simpa only [idS, one_smul] using W.comp_start hxy'
    obtain ⟨g, rfl, hDiff⟩ := localCoord_comp (hWord idS) hId hz (hGood z hz) (by omega) hxy'
    apply hInv z idS _ x (hStab idS hx) g
    intro i
    rw [← congrFun hDiff i]
    exact (close_symm hClose) i
  have hMargin : 2 * forward R + forward (R + 1) < p := by
    change 2 * forward R + forward (R + 1) < 2 * forward R + forward (R + 1) + 1
    omega
  exact add_walls F hS1 hSinv hY hZ (measurable_localCoord hBh hZ hGood hφ)
    hL (fun _ _ => hCenter) (fun _ _ => hLMove) hC' hC hMargin (fun _ _ => hDP)
    (fun _ _ _ => hMove) (fun _ _ _ _ _ _ => hCross) (fun _ _ _ _ => hLocal) (fun _ _ _ => hInternal)

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutFiniteNeighbors -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Compress an enumeration of candidates to the actual degree before
coloring, removing repetitions while preserving measurability. -/
theorem exists_color_of_bounded_degree {R : X → X → Prop} (hR : BorelRel R)
    (hs : ∀ ⦃x y⦄, R x y → R y x) {n d : ℕ} (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (hCover : ∀ x y, R x y → ∃ i, f i x = y)
    (hDegree : ∀ x, ∃ V : Finset X, V.card ≤ d ∧ ∀ y, R x y → y ∈ V) :
    ∃ c : X → Fin (d + 1), Measurable c ∧ ∀ x y, x ≠ y → R x y → c x ≠ c y := by
  classical
  let T (x : X) := Finset.univ.filter (fun i : Fin n =>
    R x (f i x) ∧ ∀ j : Fin n, j < i → f j x ≠ f i x)
  have hT (x : X) (i : Fin n) :
      i ∈ T x ↔ R x (f i x) ∧ ∀ j : Fin n, j < i → f j x ≠ f i x := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hMeasT (i : Fin n) : MeasurableSet {x | i ∈ T x} := by
    have he : {x | i ∈ T x} = {x | R x (f i x)} ∩
        ⋂ j : Fin n, {x | ¬j < i ∨ f j x ≠ f i x} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hT]
      exact and_congr_right (fun _ => forall_congr' (fun j => by tauto))
    rw [he]
    exact (hR.preimage (measurable_id.prodMk (hf i))).inter
      (MeasurableSet.iInter (fun j => (MeasurableSet.const _).union
        (measurableSet_eq_fun (hf j) (hf i)).compl))
  have hMeasEq (U : Finset (Fin n)) : MeasurableSet {x | T x = U} := by
    let V (i : Fin n) : Set X := {x | i ∈ T x}
    have he : {x | T x = U} = ⋂ i : Fin n, {x | i ∈ T x ↔ i ∈ U} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact Finset.ext_iff
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ U
    · simpa only [hi, iff_true] using hMeasT i
    · have h := (hMeasT i).compl
      change MeasurableSet {x | i ∉ T x} at h
      simpa only [hi, iff_false] using h
  have hCard (x : X) : (T x).card ≤ d := by
    obtain ⟨V, hV, hCov⟩ := hDegree x
    have hInj : Set.InjOn (fun i => f i x) (T x : Set (Fin n)) := by
      intro i hi j hj he
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim (((hT x j).mp hj).2 i h he)
      · exact h
      · exact False.elim (((hT x i).mp hi).2 j h he.symm)
    rw [← Finset.card_image_of_injOn hInj]
    exact (Finset.card_le_card (by
      rintro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hCov _ ((hT x i).mp hi).1)).trans hV
  let enum (U : Finset (Fin n)) : Fin U.card ≃ U :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let edgeOn (U : Finset (Fin n)) (i : Fin d) (x : X) :=
    if hi : i.val < U.card then f ((enum U) ⟨i.val, hi⟩).val x else x
  let edge (i : Fin d) (x : X) := edgeOn (T x) i x
  have hEdgeOn (U : Finset (Fin n)) (i : Fin d) : Measurable (edgeOn U i) := by
    by_cases hi : i.val < U.card
    · simpa only [edgeOn, dif_pos hi] using hf ((enum U) ⟨i.val, hi⟩).val
    · unfold edgeOn
      simp only [dif_neg hi]
      exact measurable_id
  have hEdge (i : Fin d) : Measurable (edge i) := by
    intro U hU
    have he : edge i ⁻¹' U = ⋃ T' : Finset (Fin n), {x | T x = T'} ∩ edgeOn T' i ⁻¹' U := by
      ext x
      simp [edge]
    rw [he]
    exact MeasurableSet.iUnion fun T' => (hMeasEq T').inter (hEdgeOn T' i hU)
  have hInside (x : X) (i : Fin d) : edge i x = x ∨ R x (edge i x) := by
    by_cases hi : i.val < (T x).card
    · right
      have hj := ((enum (T x)) (⟨i.val, hi⟩ : Fin (T x).card)).property
      simpa only [edge, edgeOn, dif_pos hi] using ((hT x _).mp hj).1
    · exact Or.inl (by simp only [edge, edgeOn, dif_neg hi])
  have hCovers (x y : X) (hxy : R x y) : ∃ i : Fin d, edge i x = y := by
    obtain ⟨j, hj⟩ := hCover x y hxy
    let U := Finset.univ.filter (fun i : Fin n => f i x = y)
    have hU : U.Nonempty := ⟨j, by simpa [U] using hj⟩
    let k := U.min' hU
    have hk : f k x = y := (Finset.mem_filter.mp (U.min'_mem hU)).2
    have hkT : k ∈ T x := by
      refine (hT x k).mpr ⟨hk ▸ hxy, ?_⟩
      intro l hl he
      have hL : l ∈ U := by simp [U, he.trans hk]
      exact (not_lt_of_ge (U.min'_le _ hL)) hl
    obtain ⟨i, hi⟩ := (enum (T x)).surjective ⟨k, hkT⟩
    refine ⟨⟨i.val, i.isLt.trans_le (hCard x)⟩, ?_⟩
    have hEq := congrArg Subtype.val hi
    simpa only [edge, edgeOn, dif_pos i.isLt, Fin.eta, hEq] using hk
  have hSymm : LocalHirschHyperfinite.FiniteNeighborColoring.Symmetric edge := by
    intro i x hne
    exact hCovers _ _ (hs ((hInside x i).resolve_left hne))
  obtain ⟨c, hc, hProp⟩ := exists_borel_greedy_coloring edge hEdge hSymm
  refine ⟨c, hc, fun x y hn hxy => ?_⟩
  obtain ⟨i, rfl⟩ := hCovers x y hxy
  exact hProp i x (Ne.symm hn)

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutPacking -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord PaletteBox LocalHirschHyperfinite

variable {H X : Type*} [CommGroup H] [MulAction H X] {B : Finset H}

private theorem flat_MetabelianProof_CutPacking_word_pow (h : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) {g : H} (hg : g ∈ B)
    (n : ℤ) : IsWord B n.natAbs (g ^ n) := by
  have hNat (m : ℕ) : IsWord B m (g ^ m) := by
    induction m with
    | zero => simpa using word_one B 0
    | succ m ih => rw [pow_succ]; exact word_mul ih (isWord_single hg)
  cases n with
  | ofNat n => simpa using hNat n
  | negSucc n =>
    have hh := word_inv h (hNat (n + 1))
    simpa only [Int.natAbs_negSucc, zpow_negSucc] using hh

theorem word_eval (h : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (v : B → ℤ) (q : ℕ)
    (hv : ∀ i, (v i).natAbs ≤ q) :
    IsWord B (B.card * q) (eval (fun i : B => (i : H)) v) := by
  classical
  have hProd (K : Finset B) : IsWord B (K.card * q) (∏ i ∈ K, (i : H) ^ (v i)) := by
    induction K using Finset.induction_on with
    | empty => simpa using word_one B 0
    | @insert i K hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact word_mul (word_mono (fun _ h => h) (hv i) (flat_MetabelianProof_CutPacking_word_pow h i.property (v i))) ih
  simpa only [eval, Finset.card_univ, Fintype.card_coe] using hProd Finset.univ

theorem word_has_coefficients {r : ℕ} {g : H} (hg : IsWord B r g) :
    ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ r) ∧ eval (fun i : B => (i : H)) v = g := by
  classical
  obtain ⟨w, hw, hLetters, rfl⟩ := hg
  suffices h : ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ w.length) ∧
      eval (fun i : B => (i : H)) v = w.prod by
    obtain ⟨v, hv, he⟩ := h
    exact ⟨v, fun i => (hv i).trans hw, he⟩
  clear hw
  induction w with
  | nil => exact ⟨0, by simp, by simp [eval_zero]⟩
  | cons b w ih =>
    obtain ⟨v, hv, he⟩ := ih (fun g hg => hLetters g (List.mem_cons_of_mem _ hg))
    let i : B := ⟨b, hLetters b List.mem_cons_self⟩
    refine ⟨Pi.single i 1 + v, ?_, ?_⟩
    · intro j
      rw [Pi.add_apply, List.length_cons]
      have h1 : (Pi.single (M := fun _ : B => ℤ) i (1 : ℤ) j).natAbs ≤ 1 := by
        by_cases h : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne h]
      have hj := hv j
      exact (Int.natAbs_add_le _ _).trans (by omega)
    · rw [eval_add, eval_single, he, List.prod_cons]

variable [Countable H] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul H X]

/-- A word-metric net has uniformly bounded degree at six times its
separation radius. The bound is independent of the radius and stabilizers. -/
theorem word_packing (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (N : ℕ)
    (x : X) (Z : Finset X)
    (hZ : ∀ y ∈ Z, (wordNear (X := X) B hInv).near (6 * N) x y)
    (hSep : ∀ y ∈ Z, ∀ z ∈ Z, (wordNear (X := X) B hInv).near N y z → y = z) :
    Z.card ≤ (12 * max 1 B.card + 1) ^ B.card := by
  classical
  let m := max 1 B.card
  let q := N / m
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmq : q * m ≤ N := Nat.div_mul_le_self _ _
  have hN : N < (q + 1) * m :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hBudget : B.card * q ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left q (le_max_right 1 B.card)).trans hmq
  have hRep (y : Z) : ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ 6 * N) ∧
      eval (fun i : B => (i : H)) v • x = y.val := by
    obtain ⟨g, hg, hgy⟩ := (wordNear_near_iff (hInv := hInv)).mp (hZ y y.property)
    obtain ⟨v, hv, he⟩ := word_has_coefficients hg
    exact ⟨v, hv, he ▸ hgy⟩
  choose v hv hEq using hRep
  let raw (y : Z) (i : B) := (v y i + (6 * N : ℕ)) / ((q + 1 : ℕ) : ℤ)
  have hraw (y : Z) (i : B) : 0 ≤ raw y i ∧ raw y i ≤ (12 * m : ℕ) := by
    have hpos : (0 : ℤ) < ((q + 1 : ℕ) : ℤ) := by positivity
    have hbox : -((6 * N : ℕ) : ℤ) ≤ v y i ∧ v y i ≤ (6 * N : ℕ) := by
      apply abs_le.mp
      rw [← Int.natCast_natAbs]
      exact_mod_cast hv y i
    have hmain : (12 * N : ℕ) < (q + 1) * (12 * m) := by
      have ht := Nat.mul_lt_mul_of_pos_left hN (by decide : 0 < 12)
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht
    constructor
    · exact Int.ediv_nonneg (by omega) hpos.le
    · have hcmp : v y i + (6 * N : ℕ) < ((12 * m : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) := by
        have hlo : v y i + (6 * N : ℕ) ≤ ((12 * N : ℕ) : ℤ) := by omega
        have hup : ((12 * N : ℕ) : ℤ) < ((12 * m : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_comm (q+1) (12*m) ▸ hmain)
        exact hlo.trans_lt hup
      exact le_of_lt ((Int.ediv_lt_iff_lt_mul hpos).mpr hcmp)
  let bin (y : Z) (i : B) : Fin (12 * m + 1) := ⟨(raw y i).toNat, by
    have h : ((raw y i).toNat : ℤ) ≤ ((12 * m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hraw y i).1]
      exact (hraw y i).2
    exact Nat.lt_succ_of_le (by exact_mod_cast h)⟩
  have hinj : Function.Injective bin := by
    intro y z hEqBin
    have hdiff (i : B) : (v z i - v y i).natAbs ≤ q := by
      have hNat := congrArg Fin.val (congrFun hEqBin i)
      change (raw y i).toNat = (raw z i).toNat at hNat
      have hcode : raw y i = raw z i := by
        have hy := (hraw y i).1
        have hz := (hraw z i).1
        omega
      have hpos : (0 : ℤ) < ((q+1 : ℕ) : ℤ) := by positivity
      have heY := Int.emod_add_mul_ediv (v y i + (6 * N : ℕ)) ((q + 1 : ℕ) : ℤ)
      have heZ := Int.emod_add_mul_ediv (v z i + (6 * N : ℕ)) ((q + 1 : ℕ) : ℤ)
      change _ + ((q + 1 : ℕ) : ℤ) * raw y i = _ at heY
      change _ + ((q + 1 : ℕ) : ℤ) * raw z i = _ at heZ
      rw [hcode] at heY
      have hY0 := Int.emod_nonneg (v y i + (6 * N : ℕ)) hpos.ne'
      have hY1 := Int.emod_lt_of_pos (v y i + (6 * N : ℕ)) hpos
      have hZ0 := Int.emod_nonneg (v z i + (6 * N : ℕ)) hpos.ne'
      have hZ1 := Int.emod_lt_of_pos (v z i + (6 * N : ℕ)) hpos
      omega
    let g := eval (fun i : B => (i : H)) (v z - v y)
    have hg : IsWord B N g :=
      word_mono (fun _ h => h) hBudget (word_eval hInv (v z - v y) q hdiff)
    apply Subtype.ext
    apply hSep y y.property z z.property
    apply (wordNear_near_iff (hInv := hInv)).mpr
    refine ⟨g, hg, ?_⟩
    rw [← hEq y, ← mul_smul, ← hEq z]
    have he : g * eval (fun i : B => (i : H)) (v y) = eval (fun i : B => (i : H)) (v z) := by
      dsimp only [g]
      rw [sub_eq_add_neg, eval_add, eval_neg, inv_mul_cancel_right]
    rw [he]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective bin hinj

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutCenters -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite PaletteWord

variable {H X : Type*} [CommGroup H] [Countable H] [MulAction H X]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul H X]

def centerPaletteSize (B : Finset H) : ℕ := (12 * max 1 B.card + 1) ^ B.card + 1

/-- Borel nets can be scheduled with a fixed palette, uniformly as the
radius of the net increases. -/
theorem exists_scheduled_centers (B : Finset H)
    (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (N : ℕ) :
    ∃ Z : Set X, ∃ q : X → Fin (centerPaletteSize B),
      MeasurableSet Z ∧ Measurable q ∧
      (∀ x, ∃ z ∈ Z, (wordNear (X := X) B hB).near N x z) ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, q z = q z' → (wordNear (X := X) B hB).near (6 * N) z z' → z = z' := by
  classical
  let P := wordNear (X := X) B hB
  have hOne : (1 : H) ∈ ball B N := (mem_ball _ _ _).mpr (word_one B N)
  have hInv (g : H) (hg : g ∈ ball B N) : g⁻¹ ∈ ball B N :=
    (mem_ball _ _ _).mpr (word_inv hB ((mem_ball _ _ _).mp hg))
  obtain ⟨c, hc, hMove, hSep⟩ := exists_measurable_move_centers (X := X) (ball B N) hOne hInv
  let Z : Set X := {x | c x = x}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hc measurable_id
  have hCover (x : X) : ∃ z ∈ Z, P.near N x z := by
    have hh : P.near N x (c x) := hMove x
    exact ⟨c x, (hSep _ _ (hMove (c x))).symm, hh⟩
  have hZS (z : X) (hz : z ∈ Z) (z' : X) (hz' : z' ∈ Z) (h : P.near N z z') : z = z' := by
    change c z = z at hz
    change c z' = z' at hz'
    have h' : P.near N (c z) (c z') := by rwa [hz, hz']
    exact hz.symm.trans ((hSep z z' h').trans hz')
  let R (x y : X) := x ∈ Z ∧ y ∈ Z ∧ P.near (6 * N) x y
  have hR : BorelRel R :=
    (hZ.preimage measurable_fst).inter ((hZ.preimage measurable_snd).inter (P.borel _))
  let U := ball B (6 * N)
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let f (i : Fin U.card) (x : X) := (e i).val • x
  have hf (i : Fin U.card) : Measurable (f i) := measurable_const_smul _
  have hEnum (x y : X) (hxy : R x y) : ∃ i, f i x = y := by
    obtain ⟨g, hg, he⟩ := hxy.2.2
    refine ⟨e.symm ⟨g, hg⟩, ?_⟩
    change (e (e.symm ⟨g, hg⟩)).val • x = y
    rwa [e.apply_symm_apply]
  let d := (12 * max 1 B.card + 1) ^ B.card
  have hD (x : X) : ∃ V : Finset X, V.card ≤ d ∧ ∀ y, R x y → y ∈ V := by
    let V := (U.image (· • x)).filter (· ∈ Z)
    have hV (y : X) (h : y ∈ V) : P.near (6 * N) x y := by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨g, hg, rfl⟩
    have hS (y : X) (hy : y ∈ V) (z : X) (hz : z ∈ V) (h : P.near N y z) : y = z :=
      hZS y (Finset.mem_filter.mp hy).2 z (Finset.mem_filter.mp hz).2 h
    refine ⟨V, word_packing hB N x V hV hS, ?_⟩
    rintro y ⟨_, hyZ, hy⟩
    obtain ⟨g, hg, rfl⟩ := hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg, hyZ⟩
  obtain ⟨q, hq, hProp⟩ := exists_color_of_bounded_degree hR
    (fun _ _ h => ⟨h.2.1, h.1, P.symm _ h.2.2⟩) f hf hEnum hD
  refine ⟨Z, q, hZ, hq, hCover, ?_⟩
  intro z hz z' hz' he hnear
  by_contra hn
  exact hProp _ _ hn ⟨hz, hz', hnear⟩ he

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutProcessRound -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  {D H : Subgroup G} [IsMulCommutative H] [IsMulCommutative D] [Group.FG D] [Group.FG H]
  {Bd : Finset D} {Bh : Finset H}
  {hBd : ∀ ⦃g⦄, g ∈ Bd → g⁻¹ ∈ Bd} {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}

def centerDomain (H : Subgroup G) (Y : Set X) : Set X :=
  RelImage (moveRel (H : Set G)) Y

theorem process_round
    {S : Finset G} {Y : Set X} {A : Set G} {T a B m : ℕ}
    {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}
    (F : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B)
    (hGen : Subgroup.closure (Bd : Set D) = ⊤)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hHA : (H : Set G) ⊆ A)
    (e : S → D →* H) (good : S → S → Prop)
    (hWord : ∀ j g, g ∈ Bd → e j g ∈ Bh)
    (hConj : ∀ (j : S) (g : D), ((e j g : H) : G) = j.val * g.val * j.val⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y, ∃ b : H, IsWord Bh 1 b ∧
      b • x = (j.val * i.val⁻¹) • x)
    (hCrossPalette : ∀ N : ℕ, 0 < N →
      ∃ q : X → Fin m, Measurable q ∧
        ∀ z ∈ centerDomain H Y, ∀ i j, ¬good i j →
          ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
            q z ≠ q (((v : G) * (j.val * i.val⁻¹) * (u : G)) • z)) :
    ∃ N B' C : ℕ, ∃ F' : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B',
      T < N ∧ (∀ j, (F.families j).support ⊆ (F'.families j).support) ∧
      F'.Protects {x | x ∈ Y ∧ WithinIsolator Bh T (10 * N) x} C := by
  classical
  let P := wordNear (X := X) Bh hBh
  let W := wordNear (X := X) Bd hBd
  obtain ⟨φ, E, Q, hφ, hFor, hGood, hInv⟩ :=
    exists_uniform_chart_bounds (X := X) Bd hBd hGen Bh T e
  let Bn : ℕ → ℕ := fun k => Nat.rec B (fun _ b => stepDiameter a b S.card E Q) k
  let m' := centerPaletteSize Bh * m
  let rad (j : Fin m') := stepRadius a (Bn j.val) S.card E Q
  let inv (j : Fin m') := stepInverse a (Bn j.val) E Q
  let N := max (T + 1) (Finset.univ.sup rad)
  let C := Finset.univ.sup inv
  have hT : T < N := (Nat.lt_succ_self T).trans_le (le_max_left _ _)
  have hN (j : Fin m') : rad j ≤ N :=
    (Finset.le_sup (f := rad) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hC (j : Fin m') : inv j ≤ C := Finset.le_sup (f := inv) (Finset.mem_univ j)
  obtain ⟨Z, q, hZ, hq, hCover, hSep⟩ :=
    exists_scheduled_centers (X := X) Bh hBh N
  obtain ⟨q', hq', hCross⟩ := hCrossPalette N ((Nat.zero_le T).trans_lt hT)
  let colors : (Fin (centerPaletteSize Bh) × Fin m) ≃ Fin m' :=
    Fintype.equivFinOfCardEq (by simp [m'])
  let color (z : X) := colors (q z, q' z)
  have hColor : Measurable color :=
    (measurable_of_countable colors).comp (hq.prodMk hq')
  let Z' (i : Fin m') : Set X := Z ∩ (centerDomain H Y ∩
    ({x | WithinIsolator Bh T (10 * N) x} ∩ {z | color z = i}))
  have hDomain : MeasurableSet (centerDomain H Y) :=
    measurableSet_relImage (moveRel_measurable (H : Set G)) (fun x y h =>
      (orbitRel_iff_move x y).mpr (moveRel_subset (Set.subset_univ (H : Set G)) x y h)) hY
  have hZ' (i : Fin m') : MeasurableSet (Z' i) := hZ.inter (hDomain.inter
    ((measurableSet_withinIsolator Bh T _).inter (measurableSet_eq_fun hColor measurable_const)))
  let CoverUpTo (k : ℕ) : Set X := ⋃ (i : Fin m') (_ : i.val < k), ⋃ z ∈ Z' i, P.ball z N
  have hStep (k : ℕ) (hk : k ≤ m') :
      ∃ Fk : State W a Y S A (Fin (abelianRank D) → Fin 2) (Bn k),
        (∀ j, (F.families j).support ⊆ (Fk.families j).support) ∧ Fk.Protects (CoverUpTo k) C := by
    induction k with
    | zero =>
      refine ⟨F, fun _ => subset_rfl, ?_⟩
      intro x y hx _
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hn, _⟩ := mem_iUnion.mp hi
      exact (Nat.not_lt_zero i.val hn).elim
    | succ k ih =>
      obtain ⟨Fk, hFk, hPk⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin m' := ⟨k, Nat.lt_of_succ_le hk⟩
      have hChoice {z z' : X} (hz : z ∈ Z' i) (hz' : z' ∈ Z' i) :
          q z = q z' ∧ q' z = q' z' := by
        have he := colors.injective (hz.2.2.2.trans hz'.2.2.2.symm)
        exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      have hSep' (z : X) (hz : z ∈ Z' i) (z' : X) (hz' : z' ∈ Z' i)
          (hNear : P.near (6 * N) z z') : z = z' :=
        hSep z hz.1 z' hz'.1 (hChoice hz hz').1 hNear
      have hCross' (z : X) (hz : z ∈ Z' i) (z' : X) (hz' : z' ∈ Z' i)
          (s t : S) (hBad : ¬ good s t) (u v : H) (hu : IsWord Bh (3 * N) u) (hv : IsWord Bh (3 * N) v) :
          ((v : G) * (t.val * s.val⁻¹) * (u : G)) • z ≠ z' := by
        intro he
        exact hCross z hz.2.1 s t hBad u v hu hv (he ▸ (hChoice hz hz').2)
      obtain ⟨Fnext, hMore, hNext⟩ := process_color Fk hS1 hSinv hY (hZ' i) hHA e good
        hWord hConj hRepair hSep' hCross' φ E Q hφ hFor (fun z hz => hGood z N hz.2.2.1) hInv (hN i)
      refine ⟨Fnext, (fun j => (hFk j).trans (hMore j)), ?_⟩
      have hold := State.protects_mono le_rfl subset_rfl hMore hPk
      intro x y hx hxy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjk, hxj⟩ := mem_iUnion.mp hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hjk) with hlt | he
      · exact hold (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hlt, hxj⟩⟩) hxy
      · have hji : j = i := Fin.ext he
        subst j
        exact W.mono (hC i) (hNext hxj hxy)
  obtain ⟨F', hIncludes, hProtected⟩ := hStep m' le_rfl
  refine ⟨N, Bn m', C, F', hT, hIncludes, ?_⟩
  intro x y hx hxy
  obtain ⟨z, hz, hClose⟩ := hCover x
  obtain ⟨u, _, hu⟩ := (wordNear_near_iff (hInv := hBh)).mp hClose
  have hxZ : z ∈ Z' (color z) :=
    ⟨hz, ⟨x, hx.1, u.val, u.property, hu⟩, hu ▸ (withinIsolator_smul Bh T _ u x).mpr hx.2, rfl⟩
  exact hProtected (mem_iUnion.mpr ⟨color z, mem_iUnion.mpr ⟨(color z).isLt,
    mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hxZ, P.symm _ hClose⟩⟩⟩⟩) hxy

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutProcessAll -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  {D H : Subgroup G} [IsMulCommutative H] [IsMulCommutative D] [Group.FG D] [Group.FG H]
  {Bd : Finset D} {Bh : Finset H}
  {hBd : ∀ ⦃g⦄, g ∈ Bd → g⁻¹ ∈ Bd} {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}

theorem process_all_rounds
    {S : Finset G} {Y : Set X} {A : Set G} {a m : ℕ}
    {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}
    (hGen : Subgroup.closure (Bd : Set D) = ⊤)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hHA : (H : Set G) ⊆ A)
    (e : S → D →* H) (good : S → S → Prop)
    (hWord : ∀ j g, g ∈ Bd → e j g ∈ Bh)
    (hConj : ∀ (j : S) (g : D), ((e j g : H) : G) = j.val * g.val * j.val⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y, ∃ b : H, IsWord Bh 1 b ∧
      b • x = (j.val * i.val⁻¹) • x)
    (hCrossPalette : ∀ N : ℕ, 0 < N →
      ∃ q : X → Fin m, Measurable q ∧
        ∀ z ∈ centerDomain H Y, ∀ i j, ¬good i j →
          ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
            q z ≠ q (((v : G) * (j.val * i.val⁻¹) * (u : G)) • z)) :
    ∃ B C : ℕ, ∃ F : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B,
      (wordNear (X := X) Bd hBd).boundComp F.uncovered a C := by
  let W := wordNear (X := X) Bd hBd
  let rank (T : ℕ) (x : X) := Module.finrank ℚ (stabilizerSpan Bh T x)
  have hSteps (k : ℕ) : ∃ T B C, ∃ F : State W a Y S A (Fin (abelianRank D) → Fin 2) B,
      F.Protects {x | rank T x < k} C := by
    induction k with
    | zero =>
      refine ⟨1, 0, 0, State.empty, ?_⟩
      intro x y hx _
      exact (Nat.not_lt_zero _ hx).elim
    | succ k ih =>
      obtain ⟨T, B, C, F, hF⟩ := ih
      obtain ⟨N, B', C', F', hT, hMore, hProtect⟩ :=
        process_round (hBh := hBh) F hGen hS1 hSinv hY hHA e good hWord hConj hRepair hCrossPalette
      refine ⟨10 * N, B', max C C', F', ?_⟩
      intro x y hx hxy
      by_cases hGood : WithinIsolator Bh T (10 * N) x
      · exact W.mono (le_max_right _ _) (hProtect ⟨(W.comp_start hxy).1, hGood⟩ hxy)
      · have hL : rank T x < rank (10 * N) x :=
          rank_strict_of_not_withinIsolator (by omega) hGood
        have hSmall : rank T x < k := by change rank (10 * N) x < k + 1 at hx; omega
        exact W.mono (le_max_left _ _) ((State.protects_mono le_rfl subset_rfl hMore hF) hSmall hxy)
  let r := Module.finrank ℚ (Rationalized (Additive H))
  obtain ⟨T, B, C, F, hF⟩ := hSteps (r + 1)
  refine ⟨B, C, F, ?_⟩
  intro x y hxy
  haveI : Module.Finite ℚ (Rationalized (Additive H)) := finite_rationalized _
  exact hF ((Submodule.finrank_le (stabilizerSpan Bh T x)).trans_lt (Nat.lt_succ_self r)) hxy

end MetabelianHyperfinite.Cut

end

/- Source: MetabelianProof.CutAbelianPaths -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set Cut PaletteWord PaletteScale LocalHirschHyperfinite
open scoped Pointwise IsMulCommutative

private def flat_MetabelianProof_CutAbelianPaths_symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :=
  U ∪ U⁻¹

private theorem flat_MetabelianProof_CutAbelianPaths_subset_symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :
    U ⊆ flat_MetabelianProof_CutAbelianPaths_symmetrize U := Finset.subset_union_left

private theorem flat_MetabelianProof_CutAbelianPaths_symmetrize_inv {G : Type*} [Group G] [DecidableEq G] {U : Finset G}
    {g : G} (hg : g ∈ flat_MetabelianProof_CutAbelianPaths_symmetrize U) : g⁻¹ ∈ flat_MetabelianProof_CutAbelianPaths_symmetrize U := by
  rcases Finset.mem_union.mp hg with hg | hg
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv hg)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp hg)

private theorem flat_MetabelianProof_CutAbelianPaths_isMulCommutative_subgroup_le {G : Type*} [Group G]
    {A D : Subgroup G} [IsMulCommutative A] (h : D ≤ A) : IsMulCommutative D :=
  IsMulCommutative.of_comm (fun u v => Subtype.ext
    (congrArg (fun a : A => a.val) (mul_comm' (Subgroup.inclusion h u) (Subgroup.inclusion h v))))

/-- Lemma 4.1. Boundaries in a finitely generated abelian subgroup cut the
remaining move components into uniformly finite sets. The families remain
separated for the prescribed moves in the ambient group. -/
theorem cutAbelianPaths
    (G X : Type*) [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (Qm P : Subgroup (G ⧸ A)) (hQm : Qm.FG) (hP : P ≤ Qm)
    (D : Subgroup G) (hD : D.FG) (hDA : D ≤ A)
    (J S : Finset G)
    (hJ₁ : 1 ∈ J) (hJinv : ∀ g ∈ J, g⁻¹ ∈ J) (hJD : ∀ g ∈ J, g ∈ D)
    (hS₁ : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hSQ : ∀ g ∈ S, QuotientGroup.mk' A g ∈ Qm)
    (Y : Set X) (hY : MeasurableSet Y)
    (hStratum : ∀ x ∈ Y,
      Qm ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) = P)
    (L₀ : Finset G) (hL₀ : ∀ g ∈ L₀, g ∈ A)
    (hRepair : ∀ s ∈ S, ∀ t ∈ S, QuotientGroup.mk' A (s * t) ∈ P →
      ∀ y ∈ Y, moveRel (L₀ : Set G) y ((s * t) • y)) :
    ∃ (F : Fin (2 ^ abelianRank D) → CellFamily G X) (L : Finset G) (N : ℕ),
      (∀ g ∈ L, g ∈ A) ∧
      (∀ i, (F i).support ⊆ Y ∧ (F i).Separated (moveRel (S : Set G)) ∧
        ∀ x y, (F i).rel x y → moveRel (L : Set G) x y) ∧
      let R := Y \ (⋃ i, (F i).support)
      ∀ x ∈ R,
        let C := {y : X | y ∈ R ∧ Relation.ReflTransGen
          (fun z w : X => z ∈ R ∧ w ∈ R ∧ moveRel (J : Set G) z w) x y}
        C.Finite ∧ C.ncard ≤ N := by
  classical
  letI : IsMulCommutative D := flat_MetabelianProof_CutAbelianPaths_isMulCommutative_subgroup_le hDA
  letI : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr hD
  obtain ⟨Bd₀, hBd₀⟩ := Group.fg_def.mp (inferInstance : Group.FG D)
  let JD := J.attach.image (fun g : J => (⟨g.val, hJD g.val g.property⟩ : D))
  let Bd := flat_MetabelianProof_CutAbelianPaths_symmetrize (Bd₀ ∪ JD)
  have hBd : ∀ ⦃g : D⦄, g ∈ Bd → g⁻¹ ∈ Bd := fun _ hg => flat_MetabelianProof_CutAbelianPaths_symmetrize_inv hg
  have hGen : Subgroup.closure (Bd : Set D) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hBd₀]
    exact Subgroup.closure_mono (fun g hg => flat_MetabelianProof_CutAbelianPaths_subset_symmetrize _ (Finset.mem_union_left _ hg))
  let W := wordNear (X := X) Bd hBd
  have hJNear (x y : X) (hxy : moveRel (J : Set G) x y) : W.near 1 x y := by
    obtain ⟨g, hg, he⟩ := hxy
    let d : D := ⟨g, hJD _ hg⟩
    have hm : d ∈ JD := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach J _, rfl⟩
    exact (wordNear_near_iff (hInv := hBd)).mpr
      ⟨d, isWord_single (flat_MetabelianProof_CutAbelianPaths_subset_symmetrize _ (Finset.mem_union_right _ hm)), he⟩
  let K := L₀ ∪ S.biUnion (fun s => Bd.image (fun d : D => s * d.val * s⁻¹))
  let H := Subgroup.closure (K : Set G)
  have hHA : H ≤ A := by
    apply (Subgroup.closure_le A).mpr
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact hL₀ _ hg
    · obtain ⟨s, _, hgs⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hgs
      exact (inferInstance : A.Normal).conj_mem _ (hDA d.property) s
  letI : IsMulCommutative H := flat_MetabelianProof_CutAbelianPaths_isMulCommutative_subgroup_le hHA
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr ⟨K, rfl⟩
  have hKh (g : G) (hg : g ∈ K) : g ∈ H := Subgroup.subset_closure hg
  let Bh := flat_MetabelianProof_CutAbelianPaths_symmetrize (K.attach.image (fun g : K => (⟨g.val, hKh _ g.property⟩ : H)))
  have hBh : ∀ ⦃g : H⦄, g ∈ Bh → g⁻¹ ∈ Bh := fun _ hg => flat_MetabelianProof_CutAbelianPaths_symmetrize_inv hg
  have hBhMem (g : H) (hg : g.val ∈ K) : g ∈ Bh :=
    flat_MetabelianProof_CutAbelianPaths_subset_symmetrize _ (Finset.mem_image.mpr ⟨⟨g.val, hg⟩, Finset.mem_attach K _, rfl⟩)
  have heMem (s : S) (d : D) : s.val * d.val * s.val⁻¹ ∈ H := by
    have him : (MulAut.conj s.val).toMonoidHom.comp D.subtype d =
        s.val * d.val * s.val⁻¹ := rfl
    rw [← him]
    have hWord : ∃ r, IsWord Bd r d :=
      (exists_isWord_iff_mem_closure hBd _).mpr (hGen ▸ Subgroup.mem_top _)
    obtain ⟨r, hr⟩ := hWord
    exact word_mem_subgroup H (fun _ hg => hKh _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s.val, s.property, hg⟩)))
      (word_map ((MulAut.conj s.val).toMonoidHom.comp D.subtype)
        (fun g hg => Finset.mem_image_of_mem _ hg) hr)
  let e (s : S) : D →* H :=
    ((MulAut.conj s.val).toMonoidHom.comp D.subtype).codRestrict H (heMem s)
  have hWord (s : S) (d : D) (hd : d ∈ Bd) : e s d ∈ Bh :=
    hBhMem _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s.val, s.property, Finset.mem_image_of_mem _ hd⟩))
  let π := QuotientGroup.mk' A
  let good (s t : S) := π (t.val * s.val⁻¹) ∈ P
  have hRepair' (s t : S) (hst : good s t) (x : X) (hx : x ∈ Y) :
      ∃ b : H, IsWord Bh 1 b ∧ b • x = (t.val * s.val⁻¹) • x := by
    obtain ⟨b, hb, he⟩ := hRepair t.val t.property s.val⁻¹ (hSinv _ s.property) hst x hx
    let b' : H := ⟨b, hKh b (Finset.mem_union_left _ hb)⟩
    exact ⟨b', isWord_single (hBhMem b' (Finset.mem_union_left _ hb)), he⟩
  let L := ProperIntegerLength.ofCountable G
  let T := S * S
  have hTInv (g : G) (hg : g ∈ T) : g⁻¹ ∈ T := by
    obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_mul.mp hg
    rw [mul_inv_rev]
    exact Finset.mul_mem_mul (hSinv _ ht) (hSinv _ hs)
  obtain ⟨b, _, hp⟩ := horizontalPaletteExplicit (X := X) A L T hTInv
  let rho := Bh.sup (fun g => L.len g.val)
  have hhor {r : ℕ} {g : H} (hg : IsWord Bh r g) : g.val ∈ horizontalWordBall A L rho r := by
    apply (word_horizontal A L rho r g.val).mp
    exact word_map H.subtype (fun u hu => (mem_generators A L rho u.val).mpr
      ⟨hHA u.property, Finset.le_sup (f := fun g => L.len g.val) hu⟩) hg
  have hπ (g : G) (hg : g ∈ A) : π g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
  have hNoA (z : X) (hz : z ∈ centerDomain H Y) (s t : S) (hBad : ¬good s t) :
      ¬ moveRel (A : Set G) z ((t.val * s.val⁻¹) • z) := by
    rintro ⟨a, ha, he⟩
    obtain ⟨x, hx, h, hh, rfl⟩ := hz
    let u := h⁻¹ * (a⁻¹ * ((t.val * s.val⁻¹) * h))
    have hfix : u • x = x := by
      have he' : (t.val * s.val⁻¹) • (h • x) = a • (h • x) := he.symm
      calc
        u • x = h⁻¹ • (a⁻¹ • ((t.val * s.val⁻¹) • (h • x))) := by simp only [u, mul_smul]
        _ = x := by rw [he', inv_smul_smul, inv_smul_smul]
    have hπu : π u = π (t.val * s.val⁻¹) := by
      simp [u, hπ h (hHA hh), hπ a ha]
    apply hBad
    change π (t.val * s.val⁻¹) ∈ P
    rw [← hStratum x hx]
    exact ⟨by rw [map_mul, map_inv]; exact Qm.mul_mem (hSQ _ t.property) (Qm.inv_mem (hSQ _ s.property)),
      ⟨u, hfix, hπu⟩⟩
  have hPalette (N : ℕ) (_ : 0 < N) :
      ∃ q : X → Fin (tripleExp (b * (rho + 1))), Measurable q ∧
        ∀ z ∈ centerDomain H Y, ∀ s t : S, ¬good s t →
          ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
            q z ≠ q (((v : G) * (t.val * s.val⁻¹) * (u : G)) • z) := by
    obtain ⟨q, hq, hGood⟩ := hp rho (3 * N)
    refine ⟨q, hq, ?_⟩
    intro z hz s t hBad u v hu hv
    have hMem : t.val * s.val⁻¹ ∈ T := Finset.mul_mem_mul t.property (hSinv _ s.property)
    simpa only [mul_smul] using hGood z _ hMem (hNoA z hz s t hBad) _ (hhor hu) _ (hhor hv)
  obtain ⟨B, C, F, hF⟩ := process_all_rounds (hBh := hBh) (hBd := hBd) (a := 1)
    hGen hS₁ hSinv hY hHA e good hWord (fun _ _ => rfl) hRepair' hPalette
  let index : (Fin (abelianRank D) → Fin 2) ≃ Fin (2 ^ abelianRank D) :=
    Fintype.equivFinOfCardEq (by simp)
  let F' (i : Fin (2 ^ abelianRank D)) := F.families (index.symm i)
  have hR : Y \ (⋃ i, (F' i).support) = F.uncovered := by
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm i, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index i, by simpa only [F', index.symm_apply_apply] using hi⟩
  obtain ⟨N, hN⟩ := W.uniformly_finite C
  refine ⟨F', F.labels, N, F.labels_mem, ?_, ?_⟩
  · intro i
    exact ⟨F.support_subset _, F.separated _, fun _ _ h => F.moves _ h⟩
  · change ∀ x ∈ Y \ (⋃ i, (F' i).support), _
    rw [hR]
    intro x hx
    let R := F.uncovered
    let U := {y : X | y ∈ R ∧ Relation.ReflTransGen
      (fun z w : X => z ∈ R ∧ w ∈ R ∧ moveRel (J : Set G) z w) x y}
    obtain ⟨Sx, hSx, hBall⟩ := hN x
    have hSub : U ⊆ (Sx : Set X) := by
      rintro y ⟨_, hy⟩
      exact hBall y (hF ⟨hx, Relation.ReflTransGen.mono
        (fun a b h => ⟨h.1, h.2.1, hJNear a b h.2.2⟩) x y hy⟩)
    exact ⟨Sx.finite_toSet.subset hSub,
      (Set.ncard_le_ncard hSub Sx.finite_toSet).trans (by simpa using hSx)⟩

end MetabelianHyperfinite

end

/- Source: MetabelianProof.RecursiveTrialLabels -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- The labels for a composition, allowing the prescribed bounds in both
directions. -/
def labelComp (C D : Set G) : Set G := D * C ∪ C * D

def labelPow (C : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => labelComp (labelPow C n) C

theorem labelComp_subset_subgroup {C D : Set G} {H : Subgroup G}
    (hC : C ⊆ H) (hD : D ⊆ H) : labelComp C D ⊆ H := by
  intro g hg
  rcases hg with hg | hg
  · obtain ⟨d, hd, c, hc, rfl⟩ := Set.mem_mul.mp hg
    exact H.mul_mem (hD hd) (hC hc)
  · obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hg
    exact H.mul_mem (hC hc) (hD hd)

theorem labelPow_subset_subgroup {C : Set G} {H : Subgroup G} (hC : C ⊆ H) (r : ℕ) :
    labelPow C r ⊆ H := by
  induction r with
  | zero => exact Set.singleton_subset_iff.mpr H.one_mem
  | succ r ih => exact labelComp_subset_subgroup ih hC

theorem labels_pow (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {C : Set G} {R : X → X → Prop} (hR : HasBoundedLabels L h C R) (r : ℕ) :
    HasBoundedLabels L h (labelPow C r) (RelPow R r) := by
  induction r with
  | zero => exact boundedLabels_eq L h {1} (Set.mem_singleton _)
  | succ r ih => exact ih.comp hR hReg

/-- Labels used by one wave, moving into the initial cell and back out. -/
def waveLabels (H C : Set G) (r : ℕ) : Set G :=
  labelComp (labelPow H r) (labelComp C (labelPow H r))

section Measurable

variable [MeasurableSpace X] [Countable G] [MeasurableConstSMul G X]

theorem trialOfCells_output_borel (L : ProperIntegerLength G) (h : X → ℕ)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    (hMeasZ : MeasurableSet Z) {H : Set G}
    (hMeasB : BorelRel B) (hMeasR : ∀ j, BorelRel (R j).rel)
    (hLabelB : HasBoundedLabels L h H B) (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (i : Fin q) : BorelRel ((trialOfCells hB hSym r hr R F Z hSep hZ).output i).rel := by
  apply priorityRow_borel (G := G)
  · exact fun j => (waveCell_borel R F hMeasZ hMeasB hLabelB.withinOrbit hMeasR
      (fun j => (hLabelR j).withinOrbit) j i.val).1
  · exact fun j => (waveCell_borel R F hMeasZ hMeasB hLabelB.withinOrbit hMeasR
      (fun j => (hLabelR j).withinOrbit) j i.val).2

theorem trialOfCells_merged_borel (L : ProperIntegerLength G) (h : X → ℕ)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    (hMeasZ : MeasurableSet Z) {H : Set G}
    (hMeasB : BorelRel B) (hMeasR : ∀ j, BorelRel (R j).rel)
    (hLabelB : HasBoundedLabels L h H B) (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (j : Fin c) : BorelRel ((trialOfCells hB hSym r hr R F Z hSep hZ).merged j).rel := by
  have hw := waveCell_borel R F hMeasZ hMeasB hLabelB.withinOrbit hMeasR
    (fun j => (hLabelR j).withinOrbit) j q
  exact merge_borel _ _ (hMeasR j) hw.1 hw.2

omit [Countable G] [MeasurableConstSMul G X] in
theorem trialOfCells_wave_labels (L : ProperIntegerLength G) (h : X → ℕ)
    (hReg : HeightRegular L h)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c : ℕ} (r : ℕ)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    {H C : Set G} (hLabelB : HasBoundedLabels L h H B)
    (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (hLabelF : ∀ j, HasBoundedLabels L h C (F j).rel)
    (j : Fin c) (i : ℕ) (hi : 2 * i + 1 ≤ r) :
    HasBoundedLabels L h (waveLabels H C r)
      (fun x y => ∃ p, wave B (R j) (finSeed F Z j) i p x ∧
        wave B (R j) (finSeed F Z j) i p y) := by
  have hp := labels_pow L h hReg (hop_labels L h hLabelB hLabelR) r
  exact (hp.comp ((hLabelF j).comp hp hReg) hReg).mono_rel
    (fun x y ⟨p, hx, hy⟩ => wave_pair_path hB hSym R F Z hi hx hy)

omit [Countable G] [MeasurableConstSMul G X] in
theorem trialOfCells_output_labels (L : ProperIntegerLength G) (h : X → ℕ)
    (hReg : HeightRegular L h)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    {H C : Set G} (hLabelB : HasBoundedLabels L h H B)
    (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (hLabelF : ∀ j, HasBoundedLabels L h C (F j).rel)
    (i : Fin q) :
    HasBoundedLabels L h (waveLabels H C r) ((trialOfCells hB hSym r hr R F Z hSep hZ).output i).rel := by
  classical
  let C₁ := waveLabels H C r
  have hA := HasBoundedLabels.iUnion_finset (L := L) (h := h)
    (Finset.univ : Finset (Fin c)) (fun _ => C₁)
    (fun j x y => ∃ p, wave B (R j) (finSeed F Z j) i.val p x ∧
      wave B (R j) (finSeed F Z j) i.val p y)
    (fun j _ => trialOfCells_wave_labels L h hReg hB hSym r R F Z hLabelB hLabelR hLabelF j _
      (by have := i.isLt; omega))
  have hSub : (⋃ j ∈ (Finset.univ : Finset (Fin c)), (fun _ : Fin c => C₁) j) ⊆ C₁ := by
    simp only [Finset.mem_univ, iUnion_true]
    exact iUnion_subset fun _ => Subset.rfl
  apply (hA.mono_labels hSub).mono_rel
  rintro x y ⟨j, _, _, p, hpx, hpy⟩
  exact ⟨j, Finset.mem_univ _, p, hpx, hpy⟩

omit [Countable G] [MeasurableConstSMul G X] in
theorem trialOfCells_merged_labels (L : ProperIntegerLength G) (h : X → ℕ)
    (hReg : HeightRegular L h)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    {H C : Set G} (hLabelB : HasBoundedLabels L h H B)
    (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (hLabelF : ∀ j, HasBoundedLabels L h C (F j).rel)
    (j : Fin c) :
    HasBoundedLabels L h (H ∪ waveLabels H C r)
      ((trialOfCells hB hSym r hr R F Z hSep hZ).merged j).rel :=
  (hLabelR j).union
    (trialOfCells_wave_labels L h hReg hB hSym r R F Z hLabelB hLabelR hLabelF j q hr)

end Measurable
end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveInvariant -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

/-- A separation is permanent once either point has been assigned. -/
def marked (R : Row X) (x y : X) : Prop :=
  (R.assigned x ∨ R.assigned y) ∧ ¬R.rel x y

/-- A carrier is spent for a pair once it merges two distinct assigned input classes. -/
def spent (input carrier : Row X) (x y : X) : Prop :=
  input.assigned x ∧ input.assigned y ∧ ¬input.rel x y ∧ carrier.rel x y

theorem marked_mono {R S : Row X} (h : R.Frozen S) {x y : X} :
    marked R x y → marked S x y := by
  rintro ⟨hx | hy, hn⟩
  · exact ⟨Or.inl (h.assigned_mono hx), fun hxy => hn (h.2 hx hxy)⟩
  · exact ⟨Or.inr (h.assigned_mono hy), fun hxy => hn (R.symm (h.2 hy (S.symm hxy)))⟩

theorem spent_mono {I I' C C' : Row X} (hI : I.Frozen I') (hC : C.rel ≤ C'.rel)
    {x y : X} :
    spent I C x y → spent I' C' x y := by
  rintro ⟨hx, hy, hIxy, hCxy⟩
  exact ⟨hI.assigned_mono hx, hI.assigned_mono hy, fun h => hIxy (hI.2 hx h), hC _ _ hCxy⟩

theorem countTrue_mono {I : Type*} [Fintype I] {P Q : I → Prop}
    (h : ∀ i, P i → Q i) : countTrue P ≤ countTrue Q := by
  classical
  exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    h i (Finset.mem_filter.mp hi).2⟩)

theorem countTrue_partition {I : Type*} [Fintype I] {P Q : I → Prop}
    (h : ∀ i, P i → Q i) :
    countTrue Q = countTrue P + countTrue (fun i => Q i ∧ ¬P i) := by
  classical
  simp only [countTrue, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : P i
  · simp [hi, h i hi]
  · simp [hi]

theorem absent_of_new_mark {R S : Row X} {x y : X}
    (h : marked (R.append S) x y) (hOld : ¬marked R x y) :
    ¬R.assigned x ∧ ¬R.assigned y := by
  have hno : ¬R.rel x y := fun hxy => h.2 (Or.inl hxy)
  exact ⟨fun hx => hOld ⟨Or.inl hx, hno⟩, fun hy => hOld ⟨Or.inr hy, hno⟩⟩

theorem marked_new_row {R S : Row X} {x y : X}
    (h : marked (R.append S) x y) (hOld : ¬marked R x y) :
    marked S x y := by
  obtain ⟨hx, hy⟩ := absent_of_new_mark h hOld
  refine ⟨?_, fun hxy => h.2 (Or.inr ⟨hx, hy, hxy⟩)⟩
  rcases h.1 with hX | hY
  · exact Or.inl (((R.assigned_append S x).mp hX).resolve_left hx)
  · exact Or.inr (((R.assigned_append S y).mp hY).resolve_left hy)

/-- Pointwise charging across one trial. Both the marked and spent counts
are persistent under insertion of whole input classes. -/
theorem trial_preserves_charge {c q : ℕ} {B : X → X → Prop}
    (T : Trial B c q) (out : Fin q → Row X) (input : Fin c → Row X)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    (hInput : ∀ j, (input j).rel ≤ (T.carrier j).rel)
    (hDom : ∀ j x, (T.carrier j).assigned x ↔ (input j).assigned x)
    {x y : X} (hxy : B x y)
    (hOld : countTrue (fun i => marked (out i) x y) ≤
      countTrue (fun j => spent (input j) (T.carrier j) x y)) :
    countTrue (fun i => marked ((out i).append (T.output i)) x y) ≤
      countTrue (fun j => spent (input j) (T.merged j) x y) := by
  have hm : ∀ i, marked (out i) x y → marked ((out i).append (T.output i)) x y :=
    fun i => marked_mono ((out i).frozen_append (T.output i))
  have hs : ∀ j, spent (input j) (T.carrier j) x y → spent (input j) (T.merged j) x y :=
    fun j => spent_mono (Row.Frozen.refl _) (T.le_merged j)
  have hNew : countTrue (fun i =>
      marked ((out i).append (T.output i)) x y ∧ ¬marked (out i) x y) ≤
    countTrue (fun j => spent (input j) (T.merged j) x y ∧
      ¬spent (input j) (T.carrier j) x y) := by
    apply countTrue_le_of_pick (W := fun i j => boundary (T.W j i.val) x y)
    · intro i hi
      have hi' := marked_new_row hi.1 hi.2
      obtain ⟨j, hj⟩ := boundary_of_assigned_split (fun j => T.coherent j _ i.isLt.le)
        hi'.1 hi'.2
      obtain ⟨hX, hY⟩ := T.assigned_pair_of_boundary hSym hxy j i hj
      have hN := T.not_related_of_boundary j i hj
      have hSpent : spent (input j) (T.merged j) x y :=
        ⟨(hDom j x).mp hX, (hDom j y).mp hY, fun h => hN (hInput j x y h),
          T.merged_pair_of_boundary hB hSym hxy j i hj⟩
      exact ⟨j, ⟨hSpent, fun h => hN h.2.2.2⟩, hj⟩
    · exact fun i i' j => T.boundary_unique hB hSym hxy j i i'
  rw [countTrue_partition hm, countTrue_partition hs]
  exact Nat.add_le_add hOld hNew

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveState -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

/-- Levels here are indexed from zero. Level zero takes equality as input,
and each higher level takes the permanently assigned outputs below it. -/
structure StageRows (X : Type*) (c : ℕ → ℕ) where
  out : (n : ℕ) → Fin (c (n + 1) + 1) → Row X
  car : (n : ℕ) → Fin (c n) → Row X

namespace StageRows

variable {c : ℕ → ℕ}

def input (s : StageRows X c) : (n : ℕ) → Fin (c n + 1) → Row X
  | 0, _ => Row.diagonal
  | n + 1, i => s.out n i

def positiveInput (s : StageRows X c) (n : ℕ) (i : Fin (c n)) : Row X :=
  s.input n i.succ

def fullyAssigned (s : StageRows X c) (n : ℕ) (x : X) : Prop :=
  ∀ i, (s.input n i).assigned x

def initialized : StageRows X c where
  out := fun _ _ => Row.empty
  car
    | 0, _ => Row.diagonal
    | _ + 1, _ => Row.empty

structure Invariant (s : StageRows X c) (B : ℕ → X → X → Prop) : Prop where
  dom : ∀ n j x, (s.car n j).assigned x ↔ (s.positiveInput n j).assigned x
  contains : ∀ n j, (s.positiveInput n j).rel ≤ (s.car n j).rel
  charge : ∀ n ⦃x y⦄, B n x y →
    countTrue (fun i => marked (s.out n i) x y) ≤
      countTrue (fun j => spent (s.positiveInput n j) (s.car n j) x y)

theorem initialized_invariant (B : ℕ → X → X → Prop) :
    (initialized (X := X) (c := c)).Invariant B := by
  constructor
  · intro n
    cases n <;> intros <;> rfl
  · intro n
    cases n <;> intro j <;> exact le_rfl
  · classical
    intro n x y _
    have hz : countTrue (fun i => marked ((initialized (X := X) (c := c)).out n i) x y) = 0 := by
      simp [countTrue, marked, initialized, Row.assigned, Row.empty]
    rw [hz]
    exact Nat.zero_le _

/-- The persistent changes made by a call of a given level. Higher carriers
can acquire fresh input classes only, so their assigned classes are frozen. -/
structure Progress (n : ℕ) (s s' : StageRows X c) : Prop where
  out_frozen : ∀ m i, (s.out m i).Frozen (s'.out m i)
  car_mono : ∀ m i, (s.car m i).rel ≤ (s'.car m i).rel
  above_frozen : ∀ m, n < m → ∀ i, (s.car m i).Frozen (s'.car m i)
  out_above_eq : ∀ m, n < m → s.out m = s'.out m

namespace Progress

theorem refl (n : ℕ) (s : StageRows X c) : Progress n s s :=
  ⟨fun _ _ => Row.Frozen.refl _, fun _ _ => le_rfl, fun _ _ _ => Row.Frozen.refl _,
    fun _ _ => rfl⟩

theorem trans {n : ℕ} {s s' s'' : StageRows X c}
    (h : Progress n s s') (h' : Progress n s' s'') : Progress n s s'' :=
  ⟨fun m i => (h.out_frozen m i).trans (h'.out_frozen m i),
    fun m i => (h.car_mono m i).trans (h'.car_mono m i),
    fun m hm i => (h.above_frozen m hm i).trans (h'.above_frozen m hm i),
    fun m hm => (h.out_above_eq m hm).trans (h'.out_above_eq m hm)⟩

theorem mono {n n' : ℕ} {s s' : StageRows X c}
    (h : Progress n s s') (hn : n ≤ n') : Progress n' s s' :=
  ⟨h.out_frozen, h.car_mono, fun _ hm => h.above_frozen _ (lt_of_le_of_lt hn hm),
    fun _ hm => h.out_above_eq _ (lt_of_le_of_lt hn hm)⟩

theorem input_frozen {n : ℕ} {s s' : StageRows X c}
    (h : Progress n s s') (m : ℕ) (i : Fin (c m + 1)) :
    (s.input m i).Frozen (s'.input m i) := by
  cases m with
  | zero => exact Row.Frozen.refl _
  | succ m => exact h.out_frozen m i

theorem fullyAssigned_mono {n : ℕ} {s s' : StageRows X c}
    (h : Progress n s s') (m : ℕ) {x : X} (hx : s.fullyAssigned m x) :
    s'.fullyAssigned m x :=
  fun i => (h.input_frozen m i).assigned_mono (hx i)

end Progress

/-- Do one trial and insert the new classes into the next level's carriers. -/
def trialStep (s : StageRows X c) (n : ℕ) {B : X → X → Prop}
    (T : Trial B (c n) (c (n + 1) + 1)) : StageRows X c where
  out := Function.update s.out n (fun i => (s.out n i).append (T.output i))
  car := Function.update (Function.update s.car n T.merged) (n + 1)
    (fun j => (s.car (n + 1) j).insertInput ((s.out n j.succ).append (T.output j.succ)))

variable {n m : ℕ} {B : X → X → Prop} (s : StageRows X c)
variable (T : Trial B (c n) (c (n + 1) + 1))

@[simp] theorem trialStep_out_eq (i : Fin (c (n + 1) + 1)) :
    (s.trialStep n T).out n i = (s.out n i).append (T.output i) := by
  simp [trialStep]

theorem trialStep_out_of_ne (h : m ≠ n) :
    (s.trialStep n T).out m = s.out m := by
  simp [trialStep, h]

@[simp] theorem trialStep_car_eq (j : Fin (c n)) :
    (s.trialStep n T).car n j = T.merged j := by
  simp [trialStep]

@[simp] theorem trialStep_car_succ (j : Fin (c (n + 1))) :
    (s.trialStep n T).car (n + 1) j =
      (s.car (n + 1) j).insertInput ((s.out n j.succ).append (T.output j.succ)) := by
  simp [trialStep]

theorem trialStep_car_of_ne (h : m ≠ n) (h' : m ≠ n + 1) :
    (s.trialStep n T).car m = s.car m := by
  simp [trialStep, h, h']

theorem input_trialStep_succ (j : Fin (c (n + 1) + 1)) :
    (s.trialStep n T).input (n + 1) j = (s.input (n + 1) j).append (T.output j) :=
  s.trialStep_out_eq T j

theorem input_trialStep_of_ne (h : m ≠ n + 1) :
    (s.trialStep n T).input m = s.input m := by
  cases m with
  | zero => rfl
  | succ m =>
    exact s.trialStep_out_of_ne T (fun hm => h (congrArg Nat.succ hm))

theorem trialStep_progress (hCar : T.carrier = s.car n) :
    Progress n s (s.trialStep n T) := by
  constructor
  · intro m i
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_out_eq T]
      exact Row.frozen_append _ _
    · rw [s.trialStep_out_of_ne T hm]
      exact Row.Frozen.refl _
  · intro m j
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_car_eq T, ← hCar]
      exact T.le_merged j
    · by_cases hm' : m = n + 1
      · subst m
        rw [s.trialStep_car_succ T]
        exact (Row.frozen_append _ _).1
      · rw [s.trialStep_car_of_ne T hm hm']
  · intro m hm j
    by_cases hm' : m = n + 1
    · subst m
      rw [s.trialStep_car_succ T]
      exact Row.frozen_append _ _
    · rw [s.trialStep_car_of_ne T hm.ne' hm']
      exact Row.Frozen.refl _
  · intro m hm
    exact (s.trialStep_out_of_ne T hm.ne').symm

variable {moves : ℕ → X → X → Prop}

theorem trialStep_domain (hs : s.Invariant moves) (hCar : T.carrier = s.car n) :
    ∀ m j x, ((s.trialStep n T).car m j).assigned x ↔
      ((s.trialStep n T).positiveInput m j).assigned x := by
  intro m j x
  by_cases hm : m = n
  · subst m
    rw [s.trialStep_car_eq T, T.merged_assigned, hCar]
    unfold positiveInput
    rw [s.input_trialStep_of_ne T (by omega)]
    exact hs.dom n j x
  · by_cases hm' : m = n + 1
    · subst m
      rw [s.trialStep_car_succ T]
      unfold positiveInput
      rw [s.input_trialStep_succ T]
      exact Row.insertInput_assigned_iff
        (oldInput := s.out n j.succ) (Row.frozen_append _ _) (hs.dom (n + 1) j) x
    · rw [s.trialStep_car_of_ne T hm hm']
      unfold positiveInput
      rw [s.input_trialStep_of_ne T hm']
      exact hs.dom m j x

theorem trialStep_contains (hs : s.Invariant moves) (hCar : T.carrier = s.car n) :
    ∀ m j, ((s.trialStep n T).positiveInput m j).rel ≤ ((s.trialStep n T).car m j).rel := by
  intro m j
  by_cases hm : m = n
  · subst m
    rw [s.trialStep_car_eq T]
    unfold positiveInput
    rw [s.input_trialStep_of_ne T (by omega)]
    have h₁ := hs.contains n j
    rw [← hCar] at h₁
    exact h₁.trans (T.le_merged j)
  · by_cases hm' : m = n + 1
    · subst m
      rw [s.trialStep_car_succ T]
      unfold positiveInput
      rw [s.input_trialStep_succ T]
      exact Row.insertInput_contains
        (oldInput := s.out n j.succ) (Row.frozen_append _ _) (hs.dom (n + 1) j)
        (hs.contains (n + 1) j)
    · rw [s.trialStep_car_of_ne T hm hm']
      unfold positiveInput
      rw [s.input_trialStep_of_ne T hm']
      exact hs.contains m j

/-- One local trial preserves the charge invariant at every level. -/
theorem trialStep_invariant (s : StageRows X c)
    (T : Trial (moves n) (c n) (c (n + 1) + 1))
    (hs : s.Invariant moves) (hCar : T.carrier = s.car n)
    (hB : ∀ x, moves n x x) (hSym : ∀ ⦃x y⦄, moves n x y → moves n y x) :
    (s.trialStep n T).Invariant moves := by
  refine ⟨s.trialStep_domain T hs hCar, s.trialStep_contains T hs hCar, ?_⟩
  intro m x y hxy
  by_cases hm : m = n
  · subst m
    have hn := trial_preserves_charge T (s.out n) (s.positiveInput n) hB hSym
      (fun j => hCar ▸ hs.contains n j) (fun j x => hCar ▸ hs.dom n j x) hxy
      (hCar ▸ hs.charge n hxy)
    have hout : (fun i => marked ((s.trialStep n T).out n i) x y) =
        (fun i => marked ((s.out n i).append (T.output i)) x y) := by
      funext i
      rw [s.trialStep_out_eq T]
    have hin : (fun j => spent ((s.trialStep n T).positiveInput n j)
        ((s.trialStep n T).car n j) x y) =
        (fun j => spent (s.positiveInput n j) (T.merged j) x y) := by
      funext j
      rw [s.trialStep_car_eq T]
      unfold positiveInput
      rw [s.input_trialStep_of_ne T (by omega)]
    rwa [hout, hin]
  · have hp := s.trialStep_progress T hCar
    rw [s.trialStep_out_of_ne T hm]
    exact (hs.charge m hxy).trans (countTrue_mono fun j =>
      spent_mono (hp.input_frozen m j.succ) (hp.car_mono m j))

end StageRows

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursivePull -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set

variable {X : Type*}

/-- The separation test passed down along a relation of test sites. -/
def childTest (T S : X → X → Prop) (u v : X) : Prop :=
  u = v ∨ RelComp (fun a b => T b a) (RelComp S T) u v

theorem childTest_step {T S : X → X → Prop} {x y u v : X}
    (hx : T x u) (hy : T y v) (hS : S x y) : childTest T S u v :=
  Or.inr ⟨x, hx, y, hS, hy⟩

/-- Pull a cell family back to the points that reach it at a test site. -/
def pullRow (T S : X → X → Prop) (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y) : Row X where
  rel := RelComp T (RelComp F.rel (fun a b => T b a))
  symm := by
    rintro x y ⟨u, hxu, v, huv, hyv⟩
    exact ⟨v, hyv, u, F.symm huv, hxu⟩
  trans := by
    rintro x y z ⟨u, hxu, v, huv, hyv⟩ ⟨w, hyw, t, hwt, hzt⟩
    have hvw : F.rel v w := hSep (F.right_assigned huv) (F.left_assigned hwt)
      (childTest_step hyv hyw (hReflexive y))
    exact ⟨u, hxu, t, F.trans huv (F.trans hvw hwt), hzt⟩

theorem pullRow_assigned (T S : X → X → Prop) (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    (x : X) : (pullRow T S F hReflexive hSep).assigned x ↔ ∃ y, T x y ∧ F.assigned y := by
  constructor
  · rintro ⟨u, hu, v, huv, _⟩
    exact ⟨u, hu, F.left_assigned huv⟩
  · rintro ⟨u, hu, huu⟩
    exact ⟨u, hu, u, huu, hu⟩

theorem pullRow_separated (T S : X → X → Prop) (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    {x y : X} (hx : (pullRow T S F hReflexive hSep).assigned x)
    (hy : (pullRow T S F hReflexive hSep).assigned y) (hxy : S x y) :
    (pullRow T S F hReflexive hSep).rel x y := by
  obtain ⟨u, hu, hFu⟩ := (pullRow_assigned T S F hReflexive hSep x).mp hx
  obtain ⟨v, hv, hFv⟩ := (pullRow_assigned T S F hReflexive hSep y).mp hy
  exact ⟨u, hu, v, hSep hFu hFv (childTest_step hu hv hxy), hv⟩

variable {G : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [MeasurableEq X]

theorem childTest_isTest {T S : X → X → Prop}
    (hT : BorelRel T) (hTo : T ≤ (MulAction.orbitRel G X).r)
    (hS : IsTest (G := G) S) : IsTest (G := G) (childTest T S) := by
  have hRev : (fun x y => T y x) ≤ (MulAction.orbitRel G X).r :=
    fun x y h => (MulAction.orbitRel G X).iseqv.symm (hTo y x h)
  have hSo : S ≤ (MulAction.orbitRel G X).r := fun _ _ h => hS.2.2.2 h
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro u v (he | ⟨x, hxu, y, hxy, hyv⟩)
    · exact Or.inl he.symm
    · exact childTest_step hyv hxu (hS.2.1 hxy)
  · have hEq : BorelRel (Eq : X → X → Prop) := measurableSet_eq_fun measurable_fst measurable_snd
    have hSb : BorelRel S := hS.2.2.1
    exact hEq.or (hT.inv.comp (hSb.comp hT hSo) hRev)
  · intro u v hh
    rcases hh with he | h
    · exact he ▸ (MulAction.orbitRel G X).iseqv.refl u
    · exact RelComp.withinOrbit hRev (RelComp.withinOrbit hSo hTo) u v h

omit [Countable G] [MeasurableConstSMul G X] [MeasurableEq X] [MeasurableSpace X] in
theorem childTest_labels (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop}
    (hT : HasBoundedLabels L h (H : Set G) T) (hS : HasBoundedLabels L h (H : Set G) S) :
    HasBoundedLabels L h (H : Set G) (childTest T S) := by
  have h₁ := ((hS.comp hT hReg).mono_labels (labelComp_subset_subgroup
    (H := H) (Subset.rfl) (Subset.rfl)))
  have h₂ := ((hT.inv.comp h₁ hReg).mono_labels (labelComp_subset_subgroup
    (H := H) (Subset.rfl) (Subset.rfl)))
  exact ((boundedLabels_eq L h (H : Set G) H.one_mem).union h₂).mono_labels (by simp)

omit [MeasurableEq X] in
theorem pullRow_borel {T S : X → X → Prop} (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    (hF : BorelRel F.rel) (hT : BorelRel T) (hTo : T ≤ (MulAction.orbitRel G X).r)
    (hFo : F.rel ≤ (MulAction.orbitRel G X).r) :
    BorelRel (pullRow T S F hReflexive hSep).rel :=
  hT.comp (hF.comp hT.inv hFo) hTo

omit [Countable G] [MeasurableConstSMul G X] [MeasurableEq X] [MeasurableSpace X] in
theorem pullRow_labels (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop} (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    (hF : HasBoundedLabels L h (H : Set G) F.rel) (hT : HasBoundedLabels L h (H : Set G) T) :
    HasBoundedLabels L h (H : Set G) (pullRow T S F hReflexive hSep).rel := by
  have h₁ := ((hF.comp hT.inv hReg).mono_labels (labelComp_subset_subgroup
    (H := H) Subset.rfl Subset.rfl))
  exact ((hT.comp h₁ hReg).mono_labels (labelComp_subset_subgroup
    (H := H) Subset.rfl Subset.rfl))

omit [MeasurableEq X] in
/-- Pull back an auxiliary cell family along the recorded test sites. -/
def pullCell (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop} (F : CellFamily G X)
    (hReflexive : ∀ x, S x x) (hSep : F.Separated (childTest T S))
    (hF : HasBoundedLabels L h (H : Set G) F.rel) (hT : HasBoundedLabels L h (H : Set G) T)
    (hTb : BorelRel T) : CellFamily G X := by
  let sep : ∀ ⦃x y⦄, (rowOfCell F).assigned x → (rowOfCell F).assigned y →
      childTest T S x y → (rowOfCell F).rel x y :=
    fun ⦃x y⦄ hx hy ht => hSep ((rowOfCell_assigned F x).mp hx) ((rowOfCell_assigned F y).mp hy) ht
  let R := pullRow T S (rowOfCell F) hReflexive sep
  exact cellOfRow L h (H : Set G) R
    (pullRow_borel _ _ _ F.measurable_rel hTb hT.withinOrbit F.withinOrbit)
    (pullRow_labels L h hReg _ _ _ hF hT)

omit [MeasurableEq X] in
theorem pullCell_spec (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop} (F : CellFamily G X)
    (hReflexive : ∀ x, S x x) (hSep : F.Separated (childTest T S))
    (hF : HasBoundedLabels L h (H : Set G) F.rel) (hT : HasBoundedLabels L h (H : Set G) T)
    (hTb : BorelRel T) :
    let P := pullCell L h hReg F hReflexive hSep hF hT hTb
    (∀ x, x ∈ P.support ↔ ∃ y, T x y ∧ y ∈ F.support) ∧
      P.Separated S ∧ HasBoundedLabels L h (H : Set G) P.rel := by
  let sep : ∀ ⦃x y⦄, (rowOfCell F).assigned x → (rowOfCell F).assigned y →
      childTest T S x y → (rowOfCell F).rel x y :=
    fun ⦃x y⦄ hx hy ht => hSep ((rowOfCell_assigned F x).mp hx) ((rowOfCell_assigned F y).mp hy) ht
  intro P
  refine ⟨fun x => ?_, ?_, pullRow_labels L h hReg (rowOfCell F) hReflexive sep hF hT⟩
  · exact (pullRow_assigned T S (rowOfCell F) hReflexive sep x).trans (by
      simp only [rowOfCell_assigned])
  · exact @pullRow_separated X T S (rowOfCell F) hReflexive sep

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveAnnotated -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
variable {c : ℕ → ℕ}

namespace StageRows

/-- The Borel and geometric bounds on the rows at the current stage. -/
structure Annotated (s : StageRows X c) (L : ProperIntegerLength G) (h : X → ℕ)
    (E : ℕ → Set G) : Prop where
  out_borel : ∀ n i, BorelRel (s.out n i).rel
  car_borel : ∀ n j, BorelRel (s.car n j).rel
  out_labels : ∀ n i, HasBoundedLabels L h (E n) (s.out n i).rel
  car_labels : ∀ n j, HasBoundedLabels L h (E n) (s.car n j).rel

variable {L : ProperIntegerLength G} {h h' : X → ℕ} {E E' : ℕ → Set G}
    {s : StageRows X c}

theorem Annotated.mono (hs : s.Annotated L h E) (he : E ≤ E') :
    s.Annotated L h E' :=
  ⟨hs.out_borel, hs.car_borel, fun n j => (hs.out_labels n j).mono_labels (he n),
    fun n j => (hs.car_labels n j).mono_labels (he n)⟩

theorem Annotated.mono_height (hs : s.Annotated L h E) (hh : h ≤ h') :
    s.Annotated L h' E :=
  ⟨hs.out_borel, hs.car_borel, fun n j => (hs.out_labels n j).mono_height hh,
    fun n j => (hs.car_labels n j).mono_height hh⟩

theorem initialized_annotated [MeasurableEq X] (L : ProperIntegerLength G) (h : X → ℕ)
    (E : ℕ → Set G) (h₁ : ∀ n, 1 ∈ E n) :
    (initialized (X := X) (c := c)).Annotated L h E := by
  have hEmptyB : BorelRel (fun _ _ : X => False) := MeasurableSet.empty
  have hEmptyL (n : ℕ) : HasBoundedLabels L h (E n) (fun _ _ : X => False) :=
    ⟨id, monotone_id, by intro _ _ hf; exact hf.elim⟩
  refine ⟨fun _ _ => hEmptyB, ?_, fun n _ => hEmptyL n, ?_⟩
  · intro n j
    cases n with
    | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
    | succ _ => exact hEmptyB
  · intro n j
    cases n with
    | zero => exact boundedLabels_eq L h (E 0) (h₁ 0)
    | succ n => exact hEmptyL (n + 1)

theorem Annotated.input_borel [MeasurableEq X] (hs : s.Annotated L h E)
    (n : ℕ) (i : Fin (c n + 1)) : BorelRel (s.input n i).rel := by
  cases n with
  | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
  | succ n => exact hs.out_borel n i

theorem Annotated.fullyAssigned_borel [MeasurableEq X] (hs : s.Annotated L h E)
    (n : ℕ) : MeasurableSet {x | s.fullyAssigned n x} := by
  rw [show {x | s.fullyAssigned n x} = ⋂ i : Fin (c n + 1), {x | (s.input n i).assigned x}
    by ext x; simp [fullyAssigned]]
  exact MeasurableSet.iInter fun i => rowAssigned_borel (hs.input_borel n i)

/-- The points passing a test after a child has completed its call. -/
def passing {X : Type*} (s : StageRows X c) (n : ℕ) (T : X → X → Prop) : Set X :=
  {x | ∀ ⦃y⦄, T x y → s.fullyAssigned n y}

theorem Annotated.passing_borel [Countable G] [MeasurableConstSMul G X] [MeasurableEq X]
    (hs : s.Annotated L h E) (n : ℕ) {T : X → X → Prop} (hT : BorelRel T)
    (hOrbit : T ≤ (MulAction.orbitRel G X).r) : MeasurableSet (s.passing n T) := by
  classical
  have he : s.passing n T =
      (RelImage (fun x y => T y x) {y | ¬s.fullyAssigned n y})ᶜ := by
    ext x
    simp only [passing, RelImage, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro hp ⟨y, hn, hxy⟩
      exact hn (hp hxy)
    · intro hn y hxy
      by_contra h
      exact hn ⟨y, h, hxy⟩
  rw [he]
  exact (measurableSet_relImage hT.inv
    (fun x y hxy => (MulAction.orbitRel G X).iseqv.symm (hOrbit y x hxy))
    (hs.fullyAssigned_borel n).compl).compl

omit [MeasurableSpace X] in
theorem Progress.hop_agrees_at {B : ℕ → X → X → Prop} {a b : ℕ}
    {s' : StageRows X c} (hprogress : Progress a s s') (hab : a < b)
    (hinv : s.Invariant B) {x : X} (hx : s.fullyAssigned b x) (y : X) :
    hop (B b) (s.car b) x y ↔ hop (B b) (s'.car b) x y := by
  constructor
  · rintro (hB | ⟨j, hj⟩)
    · exact Or.inl hB
    · exact Or.inr ⟨j, hprogress.car_mono b j x y hj⟩
  · rintro (hB | ⟨j, hj⟩)
    · exact Or.inl hB
    · exact Or.inr ⟨j, (hprogress.above_frozen b hab j).2 ((hinv.dom b j x).mpr (hx j.succ)) hj⟩

theorem trialStep_annotated (s : StageRows X c) {B : X → X → Prop} {n : ℕ}
    (T : Trial B (c n) (c (n + 1) + 1))
    (hs : s.Annotated L h E) (he : E ≤ E') (hE' : Monotone E')
    (hOutB : ∀ i, BorelRel (T.output i).rel) (hCarB : ∀ j, BorelRel (T.merged j).rel)
    (hOutL : ∀ i, HasBoundedLabels L h (E' n) (T.output i).rel)
    (hCarL : ∀ j, HasBoundedLabels L h (E' n) (T.merged j).rel) :
    (s.trialStep n T).Annotated L h E' := by
  have hs' := hs.mono he
  have hOut : ∀ i, HasBoundedLabels L h (E' n) ((s.out n i).append (T.output i)).rel :=
    fun i => (boundedLabels_append L h (hs'.out_labels n i) (hOutL i)).mono_labels (by simp)
  constructor
  · intro m i
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_out_eq T]
      exact append_borel (hs.out_borel n i) (hOutB i)
    · rw [s.trialStep_out_of_ne T hm]
      exact hs.out_borel m i
  · intro m j
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_car_eq T]
      exact hCarB j
    · by_cases hms : m = n + 1
      · subst m
        rw [s.trialStep_car_succ T]
        exact append_borel (hs.car_borel _ _) (append_borel (hs.out_borel _ _) (hOutB _))
      · rw [s.trialStep_car_of_ne T hm hms]
        exact hs.car_borel _ _
  · intro m i
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_out_eq T]
      exact hOut i
    · rw [s.trialStep_out_of_ne T hm]
      exact hs'.out_labels _ _
  · intro m j
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_car_eq T]
      exact hCarL j
    · by_cases hms : m = n + 1
      · subst m
        rw [s.trialStep_car_succ T]
        exact (boundedLabels_append L h (hs'.car_labels _ _)
          ((hOut j.succ).mono_labels (hE' (Nat.le_succ n)))).mono_labels (by simp)
      · rw [s.trialStep_car_of_ne T hm hms]
        exact hs'.car_labels _ _

end StageRows
end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveFrame -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)]

/-- The finite moves at a level. The level index is one less than the
corresponding positive index of the manuscript. -/
noncomputable def levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) : Finset G := by
  classical
  exact ((L.finite_ball (n + 1)).inter_of_left (Q.ambient (n + 1) : Set G)).toFinset

theorem mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    (g : G) : g ∈ levelMoves Q L n ↔ g ∈ L.ball (n + 1) ∧ g ∈ Q.ambient (n + 1) := by
  classical
  exact Set.Finite.mem_toFinset _

theorem one_mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ) :
    1 ∈ levelMoves Q L n :=
  (mem_levelMoves Q L n 1).mpr ⟨by simp [ProperIntegerLength.ball, L.len_one],
    (Q.ambient (n + 1)).one_mem⟩

theorem inv_mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    {g : G} (hg : g ∈ levelMoves Q L n) : g⁻¹ ∈ levelMoves Q L n := by
  obtain ⟨hL, hQ⟩ := (mem_levelMoves Q L n g).mp hg
  refine (mem_levelMoves Q L n g⁻¹).mpr ⟨?_, (Q.ambient (n + 1)).inv_mem hQ⟩
  simpa only [ProperIntegerLength.ball, mem_ofPred_eq, L.len_inv] using hL

theorem levelMoves_mono (Q : QuotientStages G A) (L : ProperIntegerLength G) :
    Monotone (levelMoves Q L) := by
  intro n m h g hg
  obtain ⟨hL, hQ⟩ := (mem_levelMoves Q L n g).mp hg
  change L.len g ≤ n + 1 at hL
  exact (mem_levelMoves Q L m g).mpr ⟨hL.trans (Nat.succ_le_succ h), Q.ambient_mono (Nat.succ_le_succ h) hQ⟩

theorem eventually_mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (g : G) : ∃ N, ∀ n, N ≤ n → g ∈ levelMoves Q L n := by
  obtain ⟨k, hk⟩ := Q.ambient_exhaustive g
  refine ⟨max k (L.len g), fun n hn => ?_⟩
  exact (mem_levelMoves Q L n g).mpr ⟨(le_max_right _ _).trans (hn.trans n.le_succ),
    Q.ambient_mono ((le_max_left _ _).trans (hn.trans n.le_succ)) hk⟩

variable [MulAction G X]

noncomputable def levelRel (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (x y : X) : Prop :=
  moveRel (levelMoves Q L n : Set G) x y

theorem levelRel_refl (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    levelRel Q L n x x :=
  ⟨1, one_mem_levelMoves Q L n, one_smul _ _⟩

theorem levelRel_symm (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    {x y : X} (h : levelRel Q L n x y) : levelRel Q L n y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem_levelMoves Q L n hg, inv_smul_smul _ _⟩

theorem eventually_levelRel (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {x y : X} (h : (MulAction.orbitRel G X).r x y) :
    ∃ N, ∀ n, N ≤ n → levelRel Q L n x y := by
  obtain ⟨g, _, rfl⟩ := (orbitRel_iff_move x y).mp h
  obtain ⟨N, hN⟩ := eventually_mem_levelMoves Q L g
  exact ⟨N, fun n hn => ⟨g, hN n hn, rfl⟩⟩

/-- Coarse label sets known before any numerical length bounds or tests. -/
structure Envelope (Q : QuotientStages G A) (L : ProperIntegerLength G) where
  label : ℕ → Set G
  monotone : Monotone label
  controlled : ∀ n, Controlled A (Q.ambient (n + 1)) (label n)
  moves_subset : ∀ n, (levelMoves Q L n : Set G) ⊆ label n

namespace Envelope

variable {Q : QuotientStages G A} {L : ProperIntegerLength G}

theorem one_mem (E : Envelope Q L) (n : ℕ) : 1 ∈ E.label n :=
  E.moves_subset n (one_mem_levelMoves Q L n)

theorem subset_ambient (E : Envelope Q L) (n : ℕ) : E.label n ⊆ Q.ambient (n + 1) :=
  (E.controlled n).subset_ambient (Q.kernel_le_ambient (n + 1))

noncomputable def initial (Q : QuotientStages G A) (L : ProperIntegerLength G) : Envelope Q L where
  label n := levelMoves Q L n
  monotone := fun _ _ h => Finset.coe_subset.mpr (levelMoves_mono Q L h)
  controlled n := Controlled.of_finite (levelMoves Q L n).finite_toSet
    (fun g hg => ((mem_levelMoves Q L n g).mp hg).2)
  moves_subset _ := Subset.rfl

/-- Propagate the labels of newly assigned rows to every later level. In
particular the next carrier can acquire those rows as new disjoint input classes. -/
def grow (E : Envelope Q L) (n : ℕ) (D : Set G)
    (hD : Controlled A (Q.ambient (n + 1)) D) : Envelope Q L where
  label m := if n ≤ m then E.label m ∪ D else E.label m
  monotone := by
    intro m k h g
    by_cases hnm : n ≤ m
    · have hnk := hnm.trans h
      simp only [if_pos hnm, if_pos hnk, mem_union]
      exact fun hg => hg.elim (fun hm => Or.inl (E.monotone h hm)) Or.inr
    · simp only [if_neg hnm]
      intro hg
      by_cases hnk : n ≤ k
      · simp only [if_pos hnk, mem_union]
        exact Or.inl (E.monotone h hg)
      · simpa only [if_neg hnk] using E.monotone h hg
  controlled m := by
    by_cases hnm : n ≤ m
    · simpa only [if_pos hnm] using
        (E.controlled m).union (hD.mono_ambient (Q.ambient_mono (Nat.succ_le_succ hnm)))
    · simpa only [if_neg hnm] using E.controlled m
  moves_subset m := by
    intro g hg
    by_cases hnm : n ≤ m
    · simp only [if_pos hnm, mem_union]
      exact Or.inl (E.moves_subset m hg)
    · simpa only [if_neg hnm] using E.moves_subset m hg

theorem label_le_grow (E : Envelope Q L) (n : ℕ) (D : Set G)
    (hD : Controlled A (Q.ambient (n + 1)) D) :
    E.label ≤ (E.grow n D hD).label := by
  intro m g hg
  by_cases hnm : n ≤ m <;> simp [grow, hnm, hg]

theorem subset_grow (E : Envelope Q L) (n : ℕ) (D : Set G)
    (hD : Controlled A (Q.ambient (n + 1)) D) : D ⊆ (E.grow n D hD).label n := by
  intro g hg
  simp [grow, hg]

end Envelope

theorem controlled_comp {H : Subgroup G} {C D : Set G}
    (hC : Controlled A H C) (hD : Controlled A H D) : Controlled A H (labelComp C D) :=
  (hD.mul hC).union (hC.mul hD)

theorem controlled_pow {H : Subgroup G} {C : Set G}
    (hC : Controlled A H C) (r : ℕ) : Controlled A H (labelPow C r) := by
  induction r with
  | zero => exact Controlled.of_finite (finite_singleton _) (singleton_subset_iff.mpr H.one_mem)
  | succ r ih => exact controlled_comp ih hC

theorem controlled_wave {H : Subgroup G} {C D : Set G} (hC : Controlled A H C)
    (hD : Controlled A H D) (r : ℕ) : Controlled A H (waveLabels C D r) :=
  controlled_comp (controlled_pow hC r) (controlled_comp hD (controlled_pow hC r))

/-- The possible realizing labels in the record of test sites and ancestors. -/
def extendPath (M T : X → X → Prop) (x y : X) : Prop := x = y ∨ RelComp M T x y

def extendPathLabels (C D : Set G) : Set G := {1} ∪ labelComp C D

theorem extendPath_controlled {H : Subgroup G} {C D : Set G}
    (hC : Controlled A H C) (hD : Controlled A H D) :
    Controlled A H (extendPathLabels C D) :=
  (Controlled.of_finite (finite_singleton _) (singleton_subset_iff.mpr H.one_mem)).union
    (controlled_comp hC hD)

theorem extendPath_bounded (L : ProperIntegerLength G) (h : X → ℕ) (reg : HeightRegular L h)
    {C D : Set G} {M T : X → X → Prop}
    (hM : HasBoundedLabels L h C M) (hT : HasBoundedLabels L h D T) :
    HasBoundedLabels L h (extendPathLabels C D) (extendPath M T) :=
  (boundedLabels_eq L h {1} (mem_singleton _)).union (hM.comp hT reg)

/-- The fixed candidate witness labels. A lift whose projection belongs to the
local stage already belongs to the ambient stage, so the middle ball can be
intersected with that ambient stage before multiplying. -/
def candidateLabels (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (C : Set G) : Set G :=
  C⁻¹ * (L.ball (m + 1) ∩ (Q.ambient (m + 1) : Set G)) * C ∩ (Q.ambient (n + 1) : Set G)

theorem candidateLabels_controlled (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) {C : Set G} (hC : Controlled A (Q.ambient (m + 1)) C) :
    Controlled A (Q.ambient (n + 1)) (candidateLabels Q L n m C) := by
  have hF : Controlled A (Q.ambient (m + 1))
      (L.ball (m + 1) ∩ (Q.ambient (m + 1) : Set G)) :=
    Controlled.of_finite ((L.finite_ball (m + 1)).inter_of_left _) inter_subset_right
  exact ((hC.inv.mul hF).mul hC).inter_ambient (Q.kernel_le_ambient (n + 1))

def candidate (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (C : Set G) (b : ℕ → ℕ) : Set X :=
  {x | Q.code (n + 1) (Q.projectedStabilizer (n + 1) x) ≤ m + 1 ∧
    Q.HasWitness L (n + 1) (candidateLabels Q L n m C) x (m + 1 + 2 * b (Q.height L (m + 1) x))}

/-- All levels at most `n` have small lifts at the origin of the test path. -/
def goodOrigin (Q : QuotientStages G A) (L : ProperIntegerLength G) (n m : ℕ) (x : X) : Prop :=
  ∀ k ≤ n, Q.stabilizerHeight L (k + 1) x ≤ m + 1

theorem goodOrigin_mono (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {n k m : ℕ} (hkn : k ≤ n) {x : X} (hx : goodOrigin Q L n m x) :
    goodOrigin Q L k m x := fun i hi => hx i (hi.trans hkn)

theorem eventually_goodOrigin (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (x : X) : ∃ N, ∀ m, N ≤ m → goodOrigin Q L n m x := by
  let H (k : ℕ) := Q.stabilizerHeight L (k + 1) x
  refine ⟨(Finset.range (n + 1)).sup H, fun m hm k hk => ?_⟩
  exact (Finset.le_sup (f := H) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
    (hm.trans (Nat.le_succ m))

theorem levelRel_bounded (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (E : Envelope Q L) (h : X → ℕ) (n : ℕ) :
    HasBoundedLabels L h (E.label n) (levelRel Q L n) :=
  (boundedLabels_moveRel L h (levelMoves Q L n)
    (fun _ hx => inv_mem_levelMoves Q L n hx)).mono_labels (E.moves_subset n)

theorem witnessLabel_mem_ambient (Q : QuotientStages G A) (n : ℕ) (x : X) {w : List G}
    (hw : w.map (QuotientGroup.mk' A) = Q.generators n (Q.projectedStabilizer n x))
    {g : G} (hg : g ∈ w) : g ∈ Q.ambient n := by
  change QuotientGroup.mk' A g ∈ Q.stage n
  have hp : QuotientGroup.mk' A g ∈ Q.generators n (Q.projectedStabilizer n x) := by
    rw [← hw]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hc : QuotientGroup.mk' A g ∈ Subgroup.closure
      {q | q ∈ Q.generators n (Q.projectedStabilizer n x)} := Subgroup.subset_closure hp
  rw [Q.generate] at hc
  exact (Q.projectedStabilizer n x).2 hc

theorem mem_candidate_of_origin (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {n m : ℕ} (hnm : n ≤ m) {C : Set G} {b : ℕ → ℕ} {o x : X}
    (ho : goodOrigin Q L n m o)
    {g : G} (hg : g ∈ C) (hgx : g • x = o) (hℓ : L.len g ≤ b (Q.height L (m + 1) x)) :
    x ∈ candidate Q L n m C b := by
  have hgo : g⁻¹ • o = x := by rw [← hgx, inv_smul_smul]
  have hAt := Q.witness_at_stabilizerHeight L (n + 1) o
  have hHeight := ho n le_rfl
  let F := L.ball (m + 1) ∩ (Q.ambient (m + 1) : Set G)
  have hF : Q.HasWitness L (n + 1) F o (m + 1) := by
    obtain ⟨w, hw, hW⟩ := hAt
    refine ⟨w, hw, fun u hu => ?_⟩
    have hLen := (hW u hu).2.2.trans hHeight
    exact ⟨⟨hLen, Q.ambient_mono (Nat.succ_le_succ hnm)
      (witnessLabel_mem_ambient Q (n + 1) o hw hu)⟩, (hW u hu).2.1, hLen⟩
  have hNew := Q.witness_conjugate L (n + 1) F g⁻¹ o hF
  rw [hgo, L.len_inv] at hNew
  refine ⟨?_, ?_⟩
  · rw [← hgo, Q.projectedStabilizer_smul']
    exact (Q.stabilizerHeight_code_le L (n + 1) o).trans hHeight
  · obtain ⟨w, hw, hW⟩ := hNew
    refine ⟨w, hw, fun u hu => ?_⟩
    obtain ⟨huF, huFix, huLen⟩ := hW u hu
    refine ⟨⟨?_, witnessLabel_mem_ambient Q (n + 1) x hw hu⟩, huFix,
      huLen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hℓ) _)⟩
    obtain ⟨v, hv, rfl⟩ := huF
    rw [inv_inv]
    exact Set.mul_mem_mul (Set.mul_mem_mul (by simpa only [Set.mem_inv, inv_inv] using hg) hv) hg

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursivePrimary -/
section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X] [MeasurableSpace X]

theorem eventually_of_debt (d : ℕ → ℕ) (R : ℕ → Prop) (N : ℕ)
    (h : by classical exact ∀ n ≥ N, d (n + 1) + (if ¬ R n then 1 else 0) ≤ d n) :
    ∃ M, ∀ n ≥ M, R n := by
  classical
  let S := d '' Ici N
  have hS : S.Nonempty := ⟨d N, ⟨N, mem_Ici.mpr le_rfl, rfl⟩⟩
  obtain ⟨M, hM, hMin⟩ := csInf_mem hS
  change N ≤ M at hM
  have hMono : ∀ n ≥ M, d n ≤ d M := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (Nat.le_of_add_right_le (h i (hM.trans hi))).trans ih
  refine ⟨M, fun n hn => ?_⟩
  by_contra hR
  have hLow : d M ≤ d (n + 1) := by
    rw [hMin]
    exact csInf_le (OrderBot.bddBelow _) ⟨n + 1, mem_Ici.mpr (hM.trans (hn.trans n.le_succ)), rfl⟩
  have hStep := h n (hM.trans hn)
  rw [if_pos hR] at hStep
  have hUpper := hMono n hn
  omega

variable {c : ℕ → ℕ} (rows : ℕ → StageRows X c)

def totalPoints : Set X :=
  {x | ∀ n i, ∃ m, ((rows m).out n i).assigned x}

theorem measurableSet_totalPoints
    (hB : ∀ m n i, BorelRel ((rows m).out n i).rel) :
    MeasurableSet (totalPoints rows) := by
  have he : totalPoints rows = ⋂ n : ℕ, ⋂ i : Fin (c (n + 1) + 1),
      ⋃ m : ℕ, {x | ((rows m).out n i).assigned x} := by
    ext x
    simp only [totalPoints, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i =>
    MeasurableSet.iUnion fun m => rowAssigned_borel (hB m n i)

variable (freeze : ∀ m n i, ((rows m).out n i).Frozen ((rows (m + 1)).out n i))

include freeze in
theorem frozen_at {m j : ℕ} (hmj : m ≤ j) (n : ℕ) (i : Fin (c (n + 1) + 1)) :
    ((rows m).out n i).Frozen ((rows j).out n i) := by
  induction j, hmj using Nat.le_induction with
  | base => exact Row.Frozen.refl _
  | succ j _ ih => exact ih.trans (freeze j n i)

/-- The final row consists of all classes that were permanently assigned. -/
def rowLimit (n : ℕ) (i : Fin (c (n + 1) + 1)) : Row X where
  rel x y := ∃ m, ((rows m).out n i).rel x y
  symm := by rintro x y ⟨m, hm⟩; exact ⟨m, ((rows m).out n i).symm hm⟩
  trans := by
    rintro x y z ⟨m, hm⟩ ⟨j, hj⟩
    exact ⟨max m j, ((rows (max m j)).out n i).trans
      ((frozen_at rows freeze (le_max_left m j) n i).1 _ _ hm)
      ((frozen_at rows freeze (le_max_right m j) n i).1 _ _ hj)⟩

theorem rowLimit_iff {n m : ℕ} {i : Fin (c (n + 1) + 1)} {x y : X}
    (hx : ((rows m).out n i).assigned x) :
    (rowLimit rows freeze n i).rel x y ↔ ((rows m).out n i).rel x y := by
  refine ⟨?_, fun h => ⟨m, h⟩⟩
  rintro ⟨j, hj⟩
  have hmax := (frozen_at rows freeze (le_max_right m j) n i).1 _ _ hj
  exact (frozen_at rows freeze (le_max_left m j) n i).2 hx hmax

include freeze in
theorem eventually_assigned {x : X} (hx : x ∈ totalPoints rows) (n : ℕ) :
    ∃ M, ∀ m ≥ M, ∀ i, ((rows m).out n i).assigned x := by
  classical
  have h (i : Fin (c (n + 1) + 1)) : ∃ m, ((rows m).out n i).assigned x := hx n i
  choose time hTime using h
  refine ⟨Finset.univ.sup time, fun m hm i => ?_⟩
  exact (frozen_at rows freeze
    ((Finset.le_sup (f := time) (Finset.mem_univ i)).trans hm) n i).assigned_mono (hTime i)

variable (L : ProperIntegerLength G) (Q : QuotientStages G A)
variable (E : ℕ → ℕ → Set G)
variable (annotation : ∀ m, (rows m).Annotated L (Q.height L (m + 1)) (E m))

/-- The row-zero classes, restricted to points where all final rows are total. -/
def limitCell (n : ℕ) : CellFamily G X where
  support := totalPoints rows
  rel := restrictRel (totalPoints rows) (rowLimit rows freeze n 0).rel
  measurable_support := measurableSet_totalPoints rows (fun m => (annotation m).out_borel)
  measurable_rel := (BorelRel.iUnion fun m => (annotation m).out_borel n 0).restrict
    (measurableSet_totalPoints rows (fun m => (annotation m).out_borel))
  endpoints_mem := fun ⦃_ _⦄ h => ⟨h.1, h.2.1⟩
  refl := fun ⦃_⦄ hx => ⟨hx, hx, hx n 0⟩
  symm := fun ⦃_ _⦄ h => ⟨h.2.1, h.1, (rowLimit rows freeze n 0).symm h.2.2⟩
  trans := fun ⦃_ _ _⦄ h k => ⟨h.1, k.2.1, (rowLimit rows freeze n 0).trans h.2.2 k.2.2⟩
  finite_class := by
    intro x
    by_cases hx : x ∈ totalPoints rows
    · obtain ⟨m, hm⟩ := hx n 0
      exact (((annotation m).out_labels n 0).finite_class x).subset
        (fun _ hz => (rowLimit_iff rows freeze hm).mp hz.2.2)
    · exact finite_empty.subset fun _ hz => (hx hz.1).elim
  within_orbit := by
    rintro x y ⟨_, _, m, hm⟩
    exact (orbitRel_iff_move x y).mp (((annotation m).out_labels n 0).withinOrbit x y hm)

theorem limit_charge (invariant : ∀ m, (rows m).Invariant (levelRel Q L))
    {x y : X} (hx : x ∈ totalPoints rows) {n : ℕ} (hxy : levelRel Q L (n + 1) x y) : by
    classical
    exact countTrue (fun i : Fin (c (n + 2)) => ¬ (rowLimit rows freeze (n + 1) i.succ).rel x y) +
      (if ¬ (rowLimit rows freeze (n + 1) 0).rel x y then 1 else 0) ≤
      countTrue (fun i : Fin (c (n + 1)) => ¬ (rowLimit rows freeze n i.succ).rel x y) := by
  classical
  obtain ⟨N, hN⟩ := eventually_assigned rows freeze hx n
  obtain ⟨M, hM⟩ := eventually_assigned rows freeze hx (n + 1)
  let t := max N M
  have hOut (i : Fin (c (n + 2) + 1)) :
      marked ((rows t).out (n + 1) i) x y ↔ ¬ (rowLimit rows freeze (n + 1) i).rel x y := by
    have ha := hM t (le_max_right N M) i
    exact ⟨fun hm hf => hm.2 ((rowLimit_iff rows freeze ha).mp hf),
      fun hf => ⟨Or.inl ha, fun hi => hf ((rowLimit_iff rows freeze ha).mpr hi)⟩⟩
  have hIn (i : Fin (c (n + 1))) :
      spent ((rows t).positiveInput (n + 1) i) ((rows t).car (n + 1) i) x y →
      ¬ (rowLimit rows freeze n i.succ).rel x y := by
    intro hs h
    exact hs.2.2.1 ((rowLimit_iff rows freeze (hN t (le_max_left N M) i.succ)).mp h)
  have hCount := (countTrue_mono fun i => (hOut i).mpr).trans
    (((invariant t).charge (n + 1) hxy).trans (countTrue_mono hIn))
  rw [countTrue_fin_succ] at hCount
  by_cases he : (rowLimit rows freeze (n + 1) 0).rel x y
  · simpa [Function.comp_def, he] using hCount
  · simpa [Function.comp_def, he, Nat.add_comm] using hCount

include annotation freeze in
theorem primaryExhaustion
    (invariant : ∀ m, (rows m).Invariant (levelRel Q L)) :
    MeasurableSet (totalPoints rows) ∧
      ∃ F : ℕ → CellFamily G X,
        (∀ n, (F n).support = totalPoints rows) ∧
        ∀ ⦃x y⦄, x ∈ totalPoints rows → y ∈ totalPoints rows →
          (MulAction.orbitRel G X).r x y → ∃ N, ∀ n ≥ N, (F n).rel x y := by
  classical
  refine ⟨measurableSet_totalPoints rows (fun m => (annotation m).out_borel),
    limitCell rows freeze L Q E annotation, fun _ => rfl, ?_⟩
  intro x y hx hy hxy
  obtain ⟨N, hN⟩ := eventually_levelRel Q L hxy
  let d (n : ℕ) := countTrue (fun i : Fin (c (n + 1)) => ¬ (rowLimit rows freeze n i.succ).rel x y)
  obtain ⟨M, hM⟩ := eventually_of_debt d (fun n => (rowLimit rows freeze (n + 1) 0).rel x y) N
    (fun n hn => limit_charge rows freeze L Q invariant hx (hN (n + 1) (hn.trans n.le_succ)))
  refine ⟨M + 1, fun n hn => ⟨hx, hy, ?_⟩⟩
  cases n with
  | zero => omega
  | succ n => exact hM n (Nat.le_of_succ_le_succ hn)

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveLocal -/
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

variable (Q : QuotientStages G A) (L : ProperIntegerLength G)

/-- First-family counts expressed in the zero-based recursion. -/
def counts (firstCount : ℕ → ℕ) (n : ℕ) : ℕ := firstCount (n + 1)

def radius (firstCount : ℕ → ℕ) (n : ℕ) : ℕ := 2 * (counts firstCount (n + 1) + 1) + 3

def Covered {k : ℕ} (F : Fin k → CellFamily G X) (x : X) : Prop :=
  ∃ i, x ∈ (F i).support

theorem measurableSet_candidate (n m : ℕ) (C : Set G) (b : ℕ → ℕ) :
    MeasurableSet (candidate Q L n m C b : Set X) := by
  have hB : Measurable (fun x : X => m + 1 + 2 * b (Q.height L (m + 1) x)) :=
    (measurable_of_countable (fun t : ℕ => m + 1 + 2 * b t)).comp (Q.measurable_height L (m + 1))
  exact ((Q.measurable_code (n + 1)) (measurableSet_Iic : MeasurableSet (Iic (m + 1)))).inter
    (Q.measurableSet_hasWitness L (n + 1) (candidateLabels Q L n m C) hB)

theorem levelRel_borel (n : ℕ) : BorelRel (levelRel Q L n : X → X → Prop) :=
  moveRel_measurable _

theorem powHop_isTest {c : ℕ} (m n p : ℕ) (E : Envelope Q L)
    {s : StageRows X c} (ha : s.Annotated L (Q.height L (m + 1)) E.label) :
    IsTest (G := G) (RelPow (hop (levelRel Q L n) (s.car n)) p) := by
  let B := levelRel (X := X) Q L n
  have hB := levelRel_bounded (X := X) Q L E (Q.height L (m + 1)) n
  have hHop := hop_labels L _ hB (ha.car_labels n)
  have hGraph := RelPow.borel (hop_borel (levelRel_borel Q L n) (ha.car_borel n))
    hHop.withinOrbit p
  exact ⟨pow_refl (hop_refl (levelRel_refl Q L n) (s.car n)) p,
    fun _ _ => pow_reverse (hop_symm (fun ⦃_ _⦄ => levelRel_symm Q L n) (s.car n)),
    hGraph.1, fun x y hxy => hGraph.2 x y hxy⟩

/-- The bound and returned-family count of a single trial are known before choosing tests. -/
structure LocalPlan (firstCount : ℕ → ℕ) (m n : ℕ) (E : Envelope Q L) (C : Set G) where
  envOut : Envelope Q L
  k : ℕ
  k_pos : 0 < k
  run :
    ∀ (s : StageRows X (counts firstCount)) (M S : X → X → Prop) (Z : Set X),
      s.Invariant (levelRel Q L) →
      s.Annotated L (Q.height L (m + 1)) E.label →
      HasBoundedLabels L (Q.height L (m + 1)) C M →
      IsTest (G := G) S →
      HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) S →
      MeasurableSet Z →
      (∀ x ∈ Z, ∀ y, RelPow (hop (levelRel Q L n) (s.car n)) (radius firstCount n) x y →
        s.fullyAssigned n y) →
      ∃ (s' : StageRows X (counts firstCount)) (F : Fin k → CellFamily G X),
        s'.Invariant (levelRel Q L) ∧
        s'.Annotated L (Q.height L (m + 1)) envOut.label ∧ StageRows.Progress n s s' ∧
        (∀ i, (F i).Separated S ∧
          HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) (F i).rel) ∧
        ∀ x ∈ Z, (∃ o, M o x ∧ goodOrigin Q L n m o) →
          (∀ i, (s'.out n i).assigned x) ∨ Covered F x

theorem localPlan_exists {firstCount : ℕ → ℕ} (cover : StageCoverBound G X A Q L firstCount)
    (m n : ℕ) (hnm : n ≤ m) (E : Envelope Q L) (C : Set G)
    (hC : Controlled A (Q.ambient (m + 1)) C) :
    Nonempty (LocalPlan (X := X) Q L firstCount m n E C) := by
  classical
  let r := radius firstCount n
  let H := E.label n
  obtain ⟨D, hD, k, hk, hCover⟩ := cover (n + 1) (m + 1) (by omega) (by omega)
    (labelPow H (2 * r + 2)) (candidateLabels Q L n m C)
    (controlled_pow (E.controlled n) _) (candidateLabels_controlled Q L n m hC)
  let W := waveLabels H D r
  have hW : Controlled A (Q.ambient (n + 1)) W := controlled_wave (E.controlled n) hD r
  let E' := E.grow n W hW
  refine ⟨⟨E', k, hk, ?_⟩⟩
  intro s M S Z hInv hAnn hM hS hSL hZ hEligible
  let h := Q.height L (m + 1) (X := X)
  let B := levelRel (X := X) Q L n
  let R := s.car n
  let P := RelPow (hop B R) (2 * r + 2)
  have hReg := Q.height_regular (X := X) L (m + 1)
  have hBL : HasBoundedLabels L h H B := levelRel_bounded Q L E h n
  have hRL : ∀ j, HasBoundedLabels L h H (R j).rel := hAnn.car_labels n
  have hPL := labels_pow L h hReg (hop_labels L h hBL hRL) (2 * r + 2)
  obtain ⟨b, hb, hM⟩ := hM
  let U := candidate Q L n m C b (X := X)
  have hUb : ∃ f : ℕ → ℕ, Monotone f ∧ ∀ x ∈ U,
      Q.code (n + 1) (Q.projectedStabilizer (n + 1) x) ≤ m + 1 ∧
      Q.HasWitness L (n + 1) (candidateLabels Q L n m C) x (f (h x)) :=
    ⟨fun t => m + 1 + 2 * b t,
      fun u v huv => Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hb huv)) _, fun _ hx => hx⟩
  have hRef : ∀ x, B x x := levelRel_refl (X := X) Q L n
  have hSym : ∀ ⦃x y⦄, B x y → B y x := fun ⦃_ _⦄ => levelRel_symm Q L n
  have hHopL : HasBoundedLabels L h H (hop B R) := hop_labels L h hBL hRL
  have hHopB : BorelRel (hop B R) := hop_borel (levelRel_borel Q L n) (hAnn.car_borel n)
  have hPB : BorelRel P := (RelPow.borel hHopB hHopL.withinOrbit (2 * r + 2)).1
  have hP : IsTest (G := G) P := by
    refine ⟨?_, ?_, hPB, fun x y hxy => hPL.withinOrbit x y hxy⟩
    · intro x
      exact pow_refl (hop_refl hRef R) (2 * r + 2) x
    · intro x y hxy
      exact pow_reverse (hop_symm hSym R) hxy
  obtain ⟨F, aux, hF, hAux, hAll⟩ := hCover P S U hP hS
    (measurableSet_candidate (X := X) Q L n m C b) hPL hSL hUb
  have hSep : ∀ j, (F j).Separated P := fun j => (hF j).2.1
  have hFL : ∀ j, HasBoundedLabels L h D (F j).rel := fun j => (hF j).2.2
  have hr : 2 * (counts firstCount (n + 1) + 1) + 1 ≤ r := by unfold r radius; omega
  have hDom : ∀ x ∈ Z, ∀ y, RelPow (hop B R) r x y → ∀ j, (R j).assigned y :=
    fun x hx y hxy j => (hInv.dom n j y).mpr (hEligible x hx y hxy j.succ)
  let T := trialOfCells hRef hSym r hr R F Z hSep hDom
  have hGrow := E.label_le_grow n W hW
  have hWave := E.subset_grow n W hW
  have hAnn' : (s.trialStep n T).Annotated L h E'.label :=
    s.trialStep_annotated T hAnn hGrow E'.monotone
      (trialOfCells_output_borel L h hRef hSym r hr R F hSep hDom hZ
        (levelRel_borel Q L n) (hAnn.car_borel n) hBL hRL)
      (trialOfCells_merged_borel L h hRef hSym r hr R F hSep hDom hZ
        (levelRel_borel Q L n) (hAnn.car_borel n) hBL hRL)
      (fun i => (trialOfCells_output_labels L h hReg hRef hSym r hr R F hSep hDom
        hBL hRL hFL i).mono_labels hWave)
      (fun j => (trialOfCells_merged_labels L h hReg hRef hSym r hr R F hSep hDom
        hBL hRL hFL j).mono_labels (union_subset (hGrow n) hWave))
  refine ⟨s.trialStep n T, aux, s.trialStep_invariant T hInv rfl hRef hSym,
    hAnn', s.trialStep_progress T rfl, fun i => (hAux i).2, ?_⟩
  rintro x hx ⟨o, hox, ho⟩
  obtain ⟨g, hg, hgx, hlen⟩ := (hM hox).2
  have hxU : x ∈ U := mem_candidate_of_origin Q L hnm ho hg hgx hlen
  rcases hAll x hxU with ⟨j, hj⟩ | hAux
  · left
    intro i
    rw [s.trialStep_out_eq T, Row.assigned_append]
    exact Or.inr (T.covered_eventually hRef
      ⟨j, x, seed_covered R F Z hx hj (hDom x hx x (pow_refl (hop_refl hRef R) r x) j)⟩ i)
  · exact Or.inr hAux

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveScan -/
section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

variable (Q : QuotientStages G A) (L : ProperIntegerLength G)

/-- Properties of the returned auxiliary rows shared by each recursive call. -/
def AuxiliaryLabels {k : ℕ} (m : ℕ) (S : X → X → Prop)
    (F : Fin k → CellFamily G X) : Prop :=
  ∀ i, (F i).Separated S ∧
    HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) (F i).rel

theorem covered_append {k ℓ : ℕ} {F : Fin k → CellFamily G X} {F' : Fin ℓ → CellFamily G X}
    {x : X} : Covered (Fin.addCases F F') x ↔ Covered F x ∨ Covered F' x := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa only [Fin.addCases_left] using hi⟩
    | right i => exact Or.inr ⟨i, by simpa only [Fin.addCases_right] using hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨i.castAdd ℓ, by simpa only [Fin.addCases_left] using hi⟩
    · exact ⟨i.natAdd k, by simpa only [Fin.addCases_right] using hi⟩

theorem AuxiliaryLabels.append {k ℓ m : ℕ} {S : X → X → Prop}
    {F : Fin k → CellFamily G X} {F' : Fin ℓ → CellFamily G X}
    (hF : AuxiliaryLabels Q L m S F) (hF' : AuxiliaryLabels Q L m S F') :
    AuxiliaryLabels Q L m S (Fin.addCases F F') := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.addCases_left] using hF i
  | right i => simpa only [Fin.addCases_right] using hF' i

/-- A planned recursive call returns a statically bounded number of auxiliary
rows. Its coverage statement also certifies use at any earlier level. -/
structure NodePlan (firstCount : ℕ → ℕ) (m n : ℕ) (E : Envelope Q L) (C : Set G) where
  envOut : Envelope Q L
  k : ℕ
  k_pos : 0 < k
  run :
    ∀ (s : StageRows X (counts firstCount)) (M S : X → X → Prop),
      s.Invariant (levelRel Q L) →
      s.Annotated L (Q.height L (m + 1)) E.label →
      HasBoundedLabels L (Q.height L (m + 1)) C M →
      IsTest (G := G) S →
      HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) S →
      ∃ (s' : StageRows X (counts firstCount)) (F : Fin k → CellFamily G X),
        s'.Invariant (levelRel Q L) ∧
        s'.Annotated L (Q.height L (m + 1)) envOut.label ∧ StageRows.Progress n s s' ∧
        AuxiliaryLabels Q L m S F ∧
        ∀ a ≤ n, ∀ x, (∃ o, M o x ∧ goodOrigin Q L a m o) →
          (∀ i, (s'.out a i).assigned x) ∨ Covered F x

/-- The result of a prefix of children of level `n`. The recorded sites
are accurate even after more children, since their assigned carrier classes
are frozen through every lower-level call. -/
structure ScanResult {firstCount : ℕ → ℕ} (m n j k : ℕ)
    (E : Envelope Q L) (D : Set G) (s : StageRows X (counts firstCount))
    (M S : X → X → Prop) where
  state : StageRows X (counts firstCount)
  path : X → X → Prop
  passed : Set X
  aux : Fin k → CellFamily G X
  invariant : state.Invariant (levelRel Q L)
  annotated : state.Annotated L (Q.height L (m + 1)) E.label
  progress : StageRows.Progress n s state
  path_borel : BorelRel path
  path_labels : HasBoundedLabels L (Q.height L (m + 1)) D path
  passed_borel : MeasurableSet passed
  init_path : j = 0 → path = Eq
  path_correct :
    ∀ {t}, StageRows.Progress n state t → ∀ x ∈ passed, ∀ y,
      path x y ↔ RelPow (hop (levelRel Q L (n + 1)) (t.car (n + 1))) j x y
  eligible :
    0 < j → ∀ x ∈ passed, ∀ y,
      RelPow (hop (levelRel Q L (n + 1)) (state.car (n + 1))) (j - 1) x y →
        state.fullyAssigned (n + 1) y
  aux_labels : AuxiliaryLabels Q L m S aux
  failed_covered :
    ∀ x ∉ passed, (∃ o, M o x ∧ goodOrigin Q L (n + 1) m o) → Covered aux x
  lower_covered :
    0 < j → ∀ a ≤ n, ∀ x, (∃ o, M o x ∧ goodOrigin Q L a m o) →
      (∀ i, (state.out a i).assigned x) ∨ Covered aux x

structure ScanPlan (firstCount : ℕ → ℕ) (m n j : ℕ)
    (E : Envelope Q L) (C : Set G) where
  envOut : Envelope Q L
  pathLabel : Set G
  pathControlled : Controlled A (Q.ambient (m + 1)) pathLabel
  k : ℕ
  run :
    ∀ (s : StageRows X (counts firstCount)) (M S : X → X → Prop),
      s.Invariant (levelRel Q L) →
      s.Annotated L (Q.height L (m + 1)) E.label →
      HasBoundedLabels L (Q.height L (m + 1)) C M →
      IsTest (G := G) S →
      HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) S →
      Nonempty (ScanResult Q L m n j k envOut pathLabel s M S)

theorem scanPlan_zero (firstCount : ℕ → ℕ) (m n : ℕ) (E : Envelope Q L) (C : Set G) :
    Nonempty (ScanPlan (X := X) Q L firstCount m n 0 E C) := by
  refine ⟨⟨E, {1}, Controlled.of_finite (finite_singleton _)
    (singleton_subset_iff.mpr ((Q.ambient (m + 1)).one_mem)), 0, ?_⟩⟩
  intro s M S hI hA _ _ _
  exact ⟨{
    state := s
    path := Eq
    passed := univ
    aux := Fin.elim0
    invariant := hI
    annotated := hA
    progress := StageRows.Progress.refl n s
    path_borel := measurableSet_eq_fun measurable_fst measurable_snd
    path_labels := boundedLabels_eq L _ {1} (mem_singleton _)
    passed_borel := MeasurableSet.univ
    init_path := fun _ => rfl
    path_correct := fun _ _ _ _ => Iff.rfl
    eligible := fun hj => (Nat.lt_irrefl _ hj).elim
    aux_labels := fun i => i.elim0
    failed_covered := fun x hx => (hx (mem_univ x)).elim
    lower_covered := fun hj => (Nat.lt_irrefl _ hj).elim }⟩

theorem scanPlan_succ {firstCount : ℕ → ℕ} {m n j : ℕ} (hnm : n + 1 ≤ m)
    {E : Envelope Q L} {C : Set G} (hC : Controlled A (Q.ambient (m + 1)) C)
    (old : ScanPlan (X := X) Q L firstCount m n j E C)
    (child : NodePlan (X := X) Q L firstCount m n old.envOut
      (extendPathLabels C old.pathLabel)) :
    Nonempty (ScanPlan (X := X) Q L firstCount m n (j + 1) E C) := by
  classical
  let H := Q.ambient (m + 1)
  let h := Q.height L (m + 1) (X := X)
  let D := old.pathLabel
  let B := levelRel (X := X) Q L (n + 1)
  have hReg := Q.height_regular (X := X) L (m + 1)
  have hDE : D ⊆ H := old.pathControlled.subset_ambient (Q.kernel_le_ambient (m + 1))
  let E' := child.envOut
  let D' := labelComp D (E'.label (n + 1))
  have hD' : Controlled A H D' :=
    controlled_comp old.pathControlled
      ((E'.controlled (n + 1)).mono_ambient (Q.ambient_mono (Nat.succ_le_succ hnm)))
  refine ⟨⟨E', D', hD', old.k + child.k, ?_⟩⟩
  intro s M S hI hA hM hS hSL
  obtain ⟨prev⟩ := old.run s M S hI hA hM hS hSL
  let T := prev.path
  have hTL : HasBoundedLabels L h (H : Set G) T := prev.path_labels.mono_labels hDE
  have hTS := childTest_isTest prev.path_borel hTL.withinOrbit hS
  have hTSL := childTest_labels L h hReg hTL hSL
  have hM' := extendPath_bounded L h hReg hM prev.path_labels
  obtain ⟨t, F, hIts, hAts, hStep, hF, hChild⟩ :=
    child.run prev.state (extendPath M T) (childTest T S) prev.invariant prev.annotated
      hM' hTS hTSL
  let P (i : Fin child.k) :=
    pullCell L h hReg (F i) hS.1 (hF i).1 (hF i).2 hTL prev.path_borel
  have hP (i : Fin child.k) :=
    pullCell_spec L h hReg (F i) hS.1 (hF i).1 (hF i).2 hTL prev.path_borel
  let all : Fin (old.k + child.k) → CellFamily G X := Fin.addCases prev.aux P
  let Z := prev.passed ∩ t.passing (n + 1) T
  let hopAt (u : StageRows X (counts firstCount)) := hop B (u.car (n + 1))
  let T' := RelComp T (hopAt t)
  have hHB : BorelRel (hopAt t) :=
    hop_borel (levelRel_borel Q L (n + 1)) (hAts.car_borel (n + 1))
  have hHL : HasBoundedLabels L h (E'.label (n + 1)) (hopAt t) :=
    hop_labels L h (levelRel_bounded Q L E' h (n + 1)) (hAts.car_labels (n + 1))
  refine ⟨{
    state := t
    path := T'
    passed := Z
    aux := all
    invariant := hIts
    annotated := hAts
    progress := prev.progress.trans hStep
    path_borel := prev.path_borel.comp hHB hTL.withinOrbit
    path_labels := prev.path_labels.comp hHL hReg
    passed_borel := prev.passed_borel.inter
      (hAts.passing_borel (n + 1) prev.path_borel hTL.withinOrbit)
    init_path := fun he => (Nat.succ_ne_zero _ he).elim
    path_correct := ?_
    eligible := ?_
    aux_labels := (AuxiliaryLabels.append Q L (F := prev.aux) (F' := P)
      prev.aux_labels (fun i => (hP i).2))
    failed_covered := ?_
    lower_covered := ?_ }⟩
  · intro u hu x hx y
    have hPaths := prev.path_correct (hStep.trans hu) x hx.1
    constructor
    · rintro ⟨z, htz, hzy⟩
      have hz := hx.2 htz
      exact ⟨z, (hPaths z).mp htz,
        (hu.hop_agrees_at (Nat.lt_succ_self _) hIts hz y).mp hzy⟩
    · rintro ⟨z, hz, hzy⟩
      have htz := (hPaths z).mpr hz
      have hza := hx.2 htz
      exact ⟨z, htz, (hu.hop_agrees_at (Nat.lt_succ_self _) hIts hza y).mpr hzy⟩
  · intro _ x hx y hy
    exact hx.2 ((prev.path_correct hStep x hx.1 y).mpr (by simpa using hy))
  · intro x hx hxOrigin
    apply covered_append.mpr
    by_cases hpx : x ∈ prev.passed
    · right
      have hFail : x ∉ t.passing (n + 1) T := fun ha => hx ⟨hpx, ha⟩
      change ¬ ∀ y, T x y → t.fullyAssigned (n + 1) y at hFail
      push Not at hFail
      obtain ⟨y, hxy, hy⟩ := hFail
      obtain ⟨o, hox, hOrig⟩ := hxOrigin
      have hY : ∃ o, extendPath M T o y ∧ goodOrigin Q L n m o :=
        ⟨o, Or.inr ⟨x, hox, hxy⟩, goodOrigin_mono Q L (Nat.le_succ n) hOrig⟩
      rcases hChild n le_rfl y hY with ha | ⟨i, hi⟩
      · exact (hy ha).elim
      · exact ⟨i, (hP i).1 x |>.mpr ⟨y, hxy, hi⟩⟩
    · exact Or.inl (prev.failed_covered x hpx hxOrigin)
  · intro _ a ha x hx
    by_cases hj : j = 0
    · have hTX : T x x := by change prev.path x x; rw [prev.init_path hj]
      obtain ⟨o, hox, hOrig⟩ := hx
      obtain hDone | ⟨i, hi⟩ := hChild a ha x ⟨o, Or.inr ⟨x, hox, hTX⟩, hOrig⟩
      · exact Or.inl hDone
      · exact Or.inr (covered_append.mpr (Or.inr ⟨i, ((hP i).1 x).mpr ⟨x, hTX, hi⟩⟩))
    · obtain hDone | hCovered := prev.lower_covered (Nat.pos_of_ne_zero hj) a ha x hx
      · exact Or.inl (fun i => (hStep.out_frozen a i).assigned_mono (hDone i))
      · exact Or.inr (covered_append.mpr (Or.inl hCovered))

theorem scanPlan_exists {firstCount : ℕ → ℕ} {m n : ℕ} (hnm : n + 1 ≤ m)
    (childPlan : ∀ E C, Controlled A (Q.ambient (m + 1)) C →
      Nonempty (NodePlan (X := X) Q L firstCount m n E C))
    (E : Envelope Q L) (C : Set G) (hC : Controlled A (Q.ambient (m + 1)) C) (j : ℕ) :
    Nonempty (ScanPlan (X := X) Q L firstCount m n j E C) := by
  induction j with
  | zero => exact scanPlan_zero Q L firstCount m n E C
  | succ j ih =>
    obtain ⟨old⟩ := ih
    obtain ⟨child⟩ := childPlan old.envOut (extendPathLabels C old.pathLabel)
      (extendPath_controlled hC old.pathControlled)
    exact scanPlan_succ Q L hnm hC old child

theorem nodePlan_exists {firstCount : ℕ → ℕ} (cover : StageCoverBound G X A Q L firstCount)
    (m n : ℕ) (hnm : n ≤ m) (E : Envelope Q L) (C : Set G)
    (hC : Controlled A (Q.ambient (m + 1)) C) :
    Nonempty (NodePlan (X := X) Q L firstCount m n E C) := by
  induction n generalizing E C with
  | zero =>
    obtain ⟨localPlan⟩ := localPlan_exists Q L cover m 0 hnm E C hC
    refine ⟨⟨localPlan.envOut, localPlan.k, localPlan.k_pos, ?_⟩⟩
    intro s M S hI hA hM hS hSL
    obtain ⟨t, F, hIt, hAt, hProg, hLabels, hCoverage⟩ :=
      localPlan.run s M S univ hI hA hM hS hSL MeasurableSet.univ
        (fun _ _ y _ _ => Row.diagonal_assigned y)
    refine ⟨t, F, hIt, hAt, hProg, hLabels, ?_⟩
    intro a ha x hx
    have he : a = 0 := Nat.eq_zero_of_le_zero ha
    subst a
    exact hCoverage x (mem_univ x) hx
  | succ n ih =>
    let r := radius firstCount (n + 1)
    obtain ⟨scan⟩ := scanPlan_exists Q L hnm
      (ih ((Nat.le_succ _).trans hnm)) E C hC (r + 1)
    obtain ⟨localPlan⟩ := localPlan_exists Q L cover m (n + 1) hnm scan.envOut C hC
    refine ⟨⟨localPlan.envOut, scan.k + localPlan.k, by have := localPlan.k_pos; omega, ?_⟩⟩
    intro s M S hI hA hM hS hSL
    obtain ⟨pass⟩ := scan.run s M S hI hA hM hS hSL
    have hEligible : ∀ x ∈ pass.passed, ∀ y,
        RelPow (hop (levelRel Q L (n + 1)) (pass.state.car (n + 1))) r x y →
          pass.state.fullyAssigned (n + 1) y := by
      intro x hx y hy
      exact pass.eligible (Nat.succ_pos _) x hx y (by simpa using hy)
    obtain ⟨t, F, hIt, hAt, hProg, hLabels, hCoverage⟩ :=
      localPlan.run pass.state M S pass.passed pass.invariant pass.annotated hM hS hSL
        pass.passed_borel hEligible
    refine ⟨t, Fin.addCases pass.aux F, hIt, hAt,
      (pass.progress.mono (Nat.le_succ n)).trans hProg,
      AuxiliaryLabels.append Q L (F := pass.aux) (F' := F) pass.aux_labels hLabels, ?_⟩
    intro a ha x hx
    by_cases he : a = n + 1
    · subst a
      by_cases hp : x ∈ pass.passed
      · rcases hCoverage x hp hx with hDone | hCovered
        · exact Or.inl hDone
        · exact Or.inr (covered_append.mpr (Or.inr hCovered))
      · exact Or.inr (covered_append.mpr (Or.inl (pass.failed_covered x hp hx)))
    · rcases pass.lower_covered (Nat.succ_pos _) a (by omega) x hx with hDone | hCovered
      · exact Or.inl (fun i => (hProg.out_frozen a i).assigned_mono (hDone i))
      · exact Or.inr (covered_append.mpr (Or.inl hCovered))

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.Auxiliary -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- A fresh trial for a total finite family. The next depth rows are extended
by singleton cells, and covered edges cannot acquire additional separations. -/
theorem auxiliaryStep (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    (B : X → X → Prop) (hB : ∀ x, B x x) (hSym : Symmetric B) (hBorel : BorelRel B)
    (H : Subgroup G) (hBL : HasBoundedLabels L h (H : Set G) B)
    {k : ℕ} (R : Fin k → CellFamily G X) (hR : ∀ j, (R j).support = univ)
    (hRL : ∀ j, HasBoundedLabels L h (H : Set G) (R j).rel)
    (k' : ℕ) (F : Fin k → CellFamily G X)
    (hSep : ∀ j, (F j).Separated
      (RelPow (hop B (fun j => rowOfCell (R j))) (2 * (2 * (k' + 1) + 1) + 2)))
    (hFL : ∀ j, HasBoundedLabels L h (H : Set G) (F j).rel) :
    ∃ next : Fin (k' + 1) → CellFamily G X,
      (∀ i, (next i).support = univ) ∧
      (∀ i, HasBoundedLabels L h (H : Set G) (next i).rel) ∧
      ∀ ⦃x y⦄, B x y → (∃ j, x ∈ (F j).support ∨ y ∈ (F j).support) →
        countTrue (fun i => ¬ (next i).rel x y) ≤ countTrue (fun j => ¬ (R j).rel x y) := by
  classical
  let R₀ : Fin k → Row X := fun j => rowOfCell (R j)
  let q := k' + 1
  let r := 2 * q + 1
  have hTotal (j : Fin k) (x : X) : (R₀ j).assigned x :=
    (rowOfCell_assigned (R j) x).mpr (by rw [hR j]; exact mem_univ _)
  have hZ : ∀ z ∈ (univ : Set X), ∀ x, RelPow (hop B R₀) r z x → ∀ j, (R₀ j).assigned x :=
    fun _ _ x _ j => hTotal j x
  let T : Trial B k q := trialOfCells hB hSym r le_rfl R₀ F univ hSep hZ
  let S (i : Fin q) : Row X := (T.output i).append Row.diagonal
  have hDiagB : BorelRel (Row.diagonal : Row X).rel := measurableSet_eq_fun measurable_fst measurable_snd
  have hDiagL : HasBoundedLabels L h (H : Set G) (Row.diagonal : Row X).rel :=
    boundedLabels_eq L h (H : Set G) H.one_mem
  have hSob (i : Fin q) : BorelRel (S i).rel := append_borel
    (trialOfCells_output_borel L h hB hSym r le_rfl R₀ F hSep hZ MeasurableSet.univ
      hBorel (fun j => (R j).measurable_rel) hBL hRL i) hDiagB
  have hW : waveLabels (H : Set G) (H : Set G) r ⊆ (H : Set G) :=
    labelComp_subset_subgroup (labelPow_subset_subgroup Subset.rfl r)
      (labelComp_subset_subgroup Subset.rfl (labelPow_subset_subgroup Subset.rfl r))
  have hSL (i : Fin q) : HasBoundedLabels L h (H : Set G) (S i).rel :=
    (boundedLabels_append L h
      ((trialOfCells_output_labels L h hReg hB hSym r le_rfl R₀ F hSep hZ hBL hRL hFL i).mono_labels hW)
      hDiagL).mono_labels (union_subset Subset.rfl Subset.rfl)
  refine ⟨fun i => cellOfRow L h H (S i) (hSob i) (hSL i), ?_, hSL, ?_⟩
  · intro i
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => ((T.output i).assigned_append Row.diagonal x).mpr
      (Or.inr (Row.diagonal_assigned x))⟩
  · intro x y hxy hCovered
    have inequality (v w : X) (hvw : B v w) (hv : ∃ j, v ∈ (F j).support) :
        countTrue (fun i => ¬ (S i).rel v w) ≤ countTrue (fun j => ¬ (R₀ j).rel v w) := by
      obtain ⟨j,hv⟩ := hv
      have hSeed : ∃ j p, T.W j 0 p v :=
        ⟨j,v,seed_covered R₀ F univ (mem_univ v) hv (hTotal j v)⟩
      have hMono : countTrue (fun i => ¬ (S i).rel v w) ≤ countTrue (fun i => ¬ (T.output i).rel v w) :=
        countTrue_le_of_pick (W := fun i j : Fin q => i = j)
          (fun i hi => ⟨i, fun hrel => hi (Or.inl hrel), rfl⟩)
          (fun _ _ _ hi hj => hi.trans hj.symm)
      exact hMono.trans (T.count_separated_outputs hB hSym hvw hSeed)
    obtain ⟨j,hj | hj⟩ := hCovered
    · exact inequality x y hxy ⟨j,hj⟩
    · have heS : (fun i => ¬ (S i).rel x y) = (fun i => ¬ (S i).rel y x) :=
        funext fun i => propext (not_congr ⟨fun hxy => (S i).symm hxy, fun hyx => (S i).symm hyx⟩)
      have heR : (fun j => ¬ (R₀ j).rel x y) = (fun j => ¬ (R₀ j).rel y x) :=
        funext fun j => propext (not_congr ⟨fun hxy => (R₀ j).symm hxy, fun hyx => (R₀ j).symm hyx⟩)
      change countTrue (fun i => ¬ (S i).rel x y) ≤ countTrue (fun j => ¬ (R₀ j).rel x y)
      rw [heS,heR]
      exact inequality y x (hSym hxy) ⟨j,hj⟩

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveBlocks -/
section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

variable (Q : QuotientStages G A) (L : ProperIntegerLength G)

/-- The label envelopes and root plans are fixed before executing any block. -/
structure Planning (firstCount : ℕ → ℕ) (m : ℕ) where
  env : Envelope Q L
  root : NodePlan (X := X) Q L firstCount m m env {1}

noncomputable def planning {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) : (m : ℕ) → Planning (X := X) Q L firstCount m
  | 0 =>
    ⟨Envelope.initial Q L, Classical.choice (nodePlan_exists Q L cover 0 0 le_rfl
      (Envelope.initial Q L) {1} (Controlled.of_finite (finite_singleton _)
        (singleton_subset_iff.mpr ((Q.ambient 1).one_mem))))⟩
  | m + 1 =>
    let E := (planning cover m).root.envOut
    ⟨E, Classical.choice (nodePlan_exists Q L cover (m + 1) (m + 1) le_rfl
      E {1} (Controlled.of_finite (finite_singleton _)
        (singleton_subset_iff.mpr ((Q.ambient (m + 2)).one_mem))))⟩

/-- Mutable rows and auxiliary input to the block with number `m`. -/
structure BlockInput {firstCount : ℕ → ℕ} {m : ℕ}
    (plan : Planning (X := X) Q L firstCount m) where
  rows : StageRows X (counts firstCount)
  aux : Fin plan.root.k → CellFamily G X
  invariant : rows.Invariant (levelRel Q L)
  annotated : rows.Annotated L (Q.height L (m + 1)) plan.env.label
  aux_total : ∀ j, (aux j).support = univ
  aux_labels : ∀ j, HasBoundedLabels L (Q.height L (m + 1))
    (Q.ambient (m + 1) : Set G) (aux j).rel

/-- A checked execution has both the next input and the depth-zero auxiliary row. -/
structure BlockExecution {firstCount : ℕ → ℕ} {m : ℕ}
    (plan : Planning (X := X) Q L firstCount m)
    (nextPlan : Planning (X := X) Q L firstCount (m + 1))
    (input : BlockInput Q L plan) where
  next : BlockInput Q L nextPlan
  reply : Fin plan.root.k → CellFamily G X
  zero : CellFamily G X
  zero_total : zero.support = univ
  progress : StageRows.Progress m input.rows next.rows
  coverage : ∀ n ≤ m, ∀ x, goodOrigin Q L n m x →
    (∀ i, (next.rows.out n i).assigned x) ∨ Covered reply x
  charge : ∀ ⦃x y⦄, levelRel Q L m x y → (Covered reply x ∨ Covered reply y) → by
    classical exact countTrue (fun j => ¬ (next.aux j).rel x y) +
      (if ¬ zero.rel x y then 1 else 0) ≤ countTrue (fun j => ¬ (input.aux j).rel x y)

theorem blockExecution_exists {firstCount : ℕ → ℕ} {m : ℕ}
    (plan : Planning (X := X) Q L firstCount m)
    (nextPlan : Planning (X := X) Q L firstCount (m + 1))
    (hPlan : nextPlan.env = plan.root.envOut) (input : BlockInput Q L plan) :
    Nonempty (BlockExecution Q L plan nextPlan input) := by
  classical
  let H := Q.ambient (m + 1)
  let h := Q.height L (m + 1) (X := X)
  let B := levelRel Q L m (X := X)
  let R := fun j => rowOfCell (input.aux j)
  let r := 2 * (nextPlan.root.k + 1) + 1
  let S := RelPow (hop B R) (2 * r + 2)
  have hReg := Q.height_regular (X := X) L (m + 1)
  have hB : ∀ x, B x x := levelRel_refl Q L m
  have hBS : ∀ ⦃x y⦄, B x y → B y x := fun ⦃_ _⦄ => levelRel_symm Q L m
  have hBB : BorelRel B := levelRel_borel Q L m
  have hBL : HasBoundedLabels L h (H : Set G) B :=
    (levelRel_bounded Q L plan.env h m).mono_labels (plan.env.subset_ambient m)
  have hRL : ∀ j, HasBoundedLabels L h (H : Set G) (R j).rel := input.aux_labels
  have hHL := hop_labels L h hBL hRL
  have hPow := RelPow.borel (hop_borel (R := R) hBB (fun j => (input.aux j).measurable_rel))
    hHL.withinOrbit (2 * r + 2)
  have hS : IsTest (G := G) S :=
    ⟨pow_refl (hop_refl hB R) _, fun _ _ => pow_reverse (hop_symm hBS R),
      hPow.1, fun x y hxy => hPow.2 x y hxy⟩
  have hSL : HasBoundedLabels L h (H : Set G) S :=
    (labels_pow L h hReg hHL (2 * r + 2)).mono_labels
      (labelPow_subset_subgroup Subset.rfl _)
  obtain ⟨t, F, hI, hA, hProg, hF, hCover⟩ := plan.root.run input.rows Eq S
    input.invariant input.annotated (boundedLabels_eq L h {1} (mem_singleton _)) hS hSL
  obtain ⟨next, hNext, hNextL, hDebt⟩ := auxiliaryStep L h hReg B hB hBS hBB H hBL
    input.aux input.aux_total input.aux_labels nextPlan.root.k F
      (fun i => (hF i).1) (fun i => (hF i).2)
  have hHeight := Q.height_mono (X := X) L (show m + 1 ≤ (m + 1) + 1 by omega)
  have hAmbient := Q.ambient_mono (show m + 1 ≤ (m + 1) + 1 by omega)
  have hAnn : t.Annotated L (Q.height L (m + 1 + 1)) nextPlan.env.label := by
    rw [hPlan]
    exact hA.mono_height hHeight
  let inp : BlockInput Q L nextPlan := {
    rows := t
    aux := fun j => next j.succ
    invariant := hI
    annotated := hAnn
    aux_total := fun j => hNext j.succ
    aux_labels := fun j => ((hNextL j.succ).mono_height hHeight).mono_labels hAmbient }
  refine ⟨⟨inp, F, next 0, hNext 0, hProg, ?_, ?_⟩⟩
  · exact fun n hn x hx => hCover n hn x ⟨x, rfl, hx⟩
  · intro x y hxy hc
    have hd := hDebt hxy (by
      rcases hc with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, Or.inl hj⟩
      · exact ⟨j, Or.inr hj⟩)
    have he := countTrue_fin_succ (fun i => ¬ (next i).rel x y)
    rw [he] at hd
    change countTrue (fun j : Fin nextPlan.root.k => ¬ (next j.succ).rel x y) +
      (if ¬ (next 0).rel x y then 1 else 0) ≤ _
    by_cases hb : (next 0).rel x y
    · simpa [Function.comp_def, hb] using hd
    · simpa [Function.comp_def, hb, Nat.add_comm] using hd

noncomputable def initialBlock {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) : BlockInput Q L (planning Q L cover 0) := by
  let plan := planning Q L cover 0
  let h := Q.height L 1 (X := X)
  let H := (Q.ambient 1 : Set G)
  have hEB : BorelRel (Eq : X → X → Prop) := measurableSet_eq_fun measurable_fst measurable_snd
  have hEL : HasBoundedLabels L h H Eq := boundedLabels_eq L h H ((Q.ambient 1).one_mem)
  let F := cellOfRow L h H Row.diagonal hEB hEL
  exact {
    rows := StageRows.initialized
    aux := fun _ => F
    invariant := StageRows.initialized_invariant _
    annotated := StageRows.initialized_annotated L h plan.env.label (fun n => plan.env.one_mem n)
    aux_total := fun _ => Set.eq_univ_of_forall Row.diagonal_assigned
    aux_labels := fun _ => hEL }

noncomputable def blockInput {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) :
    (m : ℕ) → BlockInput Q L (planning Q L cover m)
  | 0 => initialBlock Q L cover
  | m + 1 =>
    (Classical.choice (blockExecution_exists Q L (planning Q L cover m)
      (planning Q L cover (m + 1)) rfl (blockInput cover m))).next

noncomputable def blockExecution {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) (m : ℕ) :
    BlockExecution Q L (planning Q L cover m) (planning Q L cover (m + 1))
      (blockInput Q L cover m) :=
  Classical.choice (blockExecution_exists Q L (planning Q L cover m)
    (planning Q L cover (m + 1)) rfl (blockInput Q L cover m))

theorem blockExecution_next {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) (m : ℕ) :
    (blockExecution Q L cover m).next = blockInput Q L cover (m + 1) := rfl

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianProof.RecursiveExhaustion -/
section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- The permanent rows and the auxiliary rows give the two pointwise
exhaustions associated with the two-scale cover bound. -/
theorem twoExhaustions (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {firstCount : ℕ → ℕ} (cover : StageCoverBound G X A Q L firstCount) :
    ∃ U : Set X, MeasurableSet U ∧ ∃ E F : ℕ → CellFamily G X,
      (∀ n, (E n).support = U) ∧ (∀ n, (F n).support = univ) ∧
      (∀ ⦃x y⦄, x ∈ U → y ∈ U → (MulAction.orbitRel G X).r x y →
        ∃ N, ∀ n ≥ N, (E n).rel x y) ∧
      (∀ ⦃x y⦄, x ∉ U → y ∉ U → (MulAction.orbitRel G X).r x y →
        ∃ N, ∀ n ≥ N, (F n).rel x y) := by
  classical
  let rows (m : ℕ) := (blockInput Q L cover m).rows
  let U := totalPoints rows
  let P (m : ℕ) := planning Q L cover m
  let input (m : ℕ) := blockInput Q L cover m
  let exec (m : ℕ) := blockExecution Q L cover m
  have hNext (m : ℕ) : (exec m).next = input (m + 1) := blockExecution_next Q L cover m
  have hFreeze (m n : ℕ) (i : Fin (counts firstCount (n + 1) + 1)) :
      ((rows m).out n i).Frozen ((rows (m + 1)).out n i) := by
    have hP := (exec m).progress.out_frozen n i
    rw [hNext m] at hP
    exact hP
  obtain ⟨hU, E, hE, hCover⟩ := primaryExhaustion rows hFreeze L Q
    (fun m => (P m).env.label) (fun m => (input m).annotated) (fun m => (input m).invariant)
  refine ⟨U, hU, E, fun m => (exec m).zero, hE, fun m => (exec m).zero_total, hCover, ?_⟩
  intro x y hx _ hxy
  have hFail : ∃ n i, ∀ m, ¬ ((rows m).out n i).assigned x := by
    change ¬ ∀ n i, ∃ m, ((rows m).out n i).assigned x at hx
    push Not at hx
    exact hx
  obtain ⟨n, i, hFail⟩ := hFail
  obtain ⟨Ng, hNg⟩ := eventually_goodOrigin Q L n x
  obtain ⟨Ne, hNe⟩ := eventually_levelRel Q L hxy
  let N := max n (max Ng Ne)
  let d (m : ℕ) := countTrue (fun j => ¬ ((input m).aux j).rel x y)
  apply eventually_of_debt d (fun m => (exec m).zero.rel x y) N
  intro m hm
  have hnm := (le_max_left n (max Ng Ne)).trans hm
  have hg := hNg m ((le_max_left Ng Ne).trans ((le_max_right n (max Ng Ne)).trans hm))
  have he := hNe m ((le_max_right Ng Ne).trans ((le_max_right n (max Ng Ne)).trans hm))
  have ha := (exec m).coverage n hnm x hg
  have hReply : Covered (exec m).reply x := by
    rcases ha with hDone | hReply
    · have hApp := hDone i
      rw [hNext m] at hApp
      exact (hFail (m + 1) hApp).elim
    · exact hReply
  have hCharge := (exec m).charge he (Or.inl hReply)
  rw [hNext m] at hCharge
  by_cases hz : (exec m).zero.rel x y
  · simpa [d, hz] using hCharge
  · simpa [d, hz] using hCharge

end MetabelianHyperfinite.Recursive

end

/- Source: MetabelianHyperfinite -/
section

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- Theorem 1.1. Every Borel action of a countable metabelian group
on a standard Borel space induces a hyperfinite orbit equivalence relation. -/
theorem metabelianOrbit_hyperfinite (G X : Type*) [Group G] [Countable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] (hG : IsMulCommutative (commutator G)) :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by
  classical
  let A := commutator G
  letI : IsMulCommutative A := hG
  letI : IsMulCommutative (G ⧸ A) := inferInstanceAs (IsMulCommutative (Abelianization G))
  let Q := QuotientStages.ofCountable A
  let L := ProperIntegerLength.ofCountable G
  have cut : HasAbelianCut G X A := cutAbelianPaths G X A
  choose e he using Q.exists_stageDADBound
  have cover : StageCoverBound G X A Q L (fun n => 2 * (6 ^ e n + 1)) := by
    refine stageCoverBound_of_pieces Q L (fun n => 6 ^ e n) ?_
    intro n m hn hnm C W hC hW hC₁ hInv P _
    obtain ⟨C',hC',k,hk,hPiece⟩ := exists_stagePieceCover cut Q L n m hn hnm P C W
      hC hW hC₁ (fun _ hg => hInv hg) (6 ^ e n) (he n (Q.stageStabilizer n P.val))
    exact ⟨C',k,hC',hk,hPiece⟩
  obtain ⟨U,hU,E,F,hE,hF,hEevent,hFevent⟩ := Recursive.twoExhaustions Q L cover
  exact hyperfinite_of_two_exhaustions U hU E F hE hF hEevent hFevent

end MetabelianHyperfinite

end

open MetabelianHyperfinite

theorem solution (G X : Type*) [Group G] [Countable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] (hG : IsMulCommutative (commutator G)) :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by
  exact MetabelianHyperfinite.metabelianOrbit_hyperfinite G X hG
