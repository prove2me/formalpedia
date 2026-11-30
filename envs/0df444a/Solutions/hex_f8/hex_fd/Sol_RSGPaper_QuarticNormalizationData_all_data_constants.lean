-- Prove2me | solution 1 for RSGPaper.QuarticNormalizationData.all_data_constants
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:51:44.947061+00:00
-- url     : https://prove2.me/submissions/6091e78f-d8f5-4f52-91d1-98860426d5eb

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

variable {k : ℕ}

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

variable {side : ℕ}

theorem sliceSupport_injective : Function.Injective (@sliceSupport side) := by
  rintro ⟨p,b,a,x,y⟩ ⟨p',b',a',x',y'⟩ equal
  have select : selector (side := side) p ∈ sliceSupport ⟨p',b',a',x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have shared : p = p' := by
    simpa [sliceSupport,selector,auxiliary,leftCore,rightCore] using select
  subst p'
  have aux : auxiliary p b a ∈ sliceSupport ⟨p,b',a',x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have same_aux : b = b' ∧ a = a' := by simpa [sliceSupport,selector,auxiliary,leftCore,rightCore] using aux
  obtain ⟨rfl,rfl⟩ := same_aux
  have distinct : (opposite p).val.1 ≠ (opposite p).val.2 := ne_of_lt (opposite p).property
  have first : leftCore (⟨p,b,a,x,y⟩ : SliceTerm side) ∈ sliceSupport ⟨p,b,a,x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have second : rightCore (⟨p,b,a,x,y⟩ : SliceTerm side) ∈ sliceSupport ⟨p,b,a,x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have xeq : x = x' := by simpa [sliceSupport,selector,auxiliary,leftCore,rightCore,distinct] using first
  have yeq : y = y' := by simpa [sliceSupport,selector,auxiliary,leftCore,rightCore,Ne.symm distinct] using second
  rw [xeq,yeq]

theorem real_and_fixed_disjoint (slot : Slot side) (t : SliceTerm side) : realSupport slot ≠ sliceSupport t := by
  intro equal
  have present : selector (side := side) t.allocation ∈ realSupport slot := by
    rw [equal]
    simp [sliceSupport]
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
  cases eq

end RSGPaper.QuarticSliceLayout

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

lemma frobenius_square : Function.Bijective (fun a : F => a ^ 2) := by
  have identity := FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  rw [ZMod.card] at identity
  rw [← identity]
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).bijective

lemma trace_square (a : F) : trace (a ^ 2) = trace a := by
  have identity := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F) a
  rw [ZMod.card] at identity
  rw [← identity, Algebra.trace_eq_of_algEquiv]

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem fixed_read (term : SliceTerm side) : fixedQuartic (sliceSupport term) = traceValue term := by
  classical
  unfold fixedQuartic
  rw [Finset.sum_eq_single term]
  · simp
  · intro other _ distinct
    exact if_neg fun same => distinct (sliceSupport_injective same)
  · simp

theorem slice_read (weight : Slot side → Bit) (term : SliceTerm side) :
    channelCoefficients weight (sliceSupport term) = traceValue term := by
  have diff : sliceSupport term ≠ polarityTags side := by
    intro equal
    have sizes := congrArg Finset.card equal
    rw [slice_card,polarity_card] at sizes
    omega
  rw [channelCoefficients,fixedCubic,if_neg diff,zero_add,fixed_read,
    real_vanishes weight (fun slot => real_and_fixed_disjoint slot term),add_zero]



end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

noncomputable section

namespace RSGPaper.QuarticPairSlices

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F] [Finite F]

local notation "K" => ZMod 2
local notation "Tr" => Algebra.trace (ZMod 2) F

def form (u v : F) : F × F →ₗ[K] K :=
  ((Algebra.traceForm K F) u).comp (LinearMap.fst K F F) +
    ((Algebra.traceForm K F) v).comp (LinearMap.snd K F F)

theorem form_read (u v x y : F) : form u v (x,y) = Tr (u*x + v*y) := by
  simp only [form, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    Algebra.traceForm_apply, map_add]

theorem form_surjective (f : F × F →ₗ[K] K) : ∃ u v : F, form u v = f := by
  let tracePair := (Algebra.traceForm K F).toDual (traceForm_nondegenerate K F)
  obtain ⟨u,hU⟩ := tracePair.surjective (f.comp (LinearMap.inl K F F))
  obtain ⟨v,hV⟩ := tracePair.surjective (f.comp (LinearMap.inr K F F))
  refine ⟨u,v,?_⟩
  apply DFunLike.ext
  rintro ⟨x,y⟩
  have readU : Tr (u*x) = f (x,0) := DFunLike.congr_fun hU x
  have readV : Tr (v*y) = f (0,y) := DFunLike.congr_fun hV y
  rw [form_read, map_add, readU, readV, ← map_add]
  simp

theorem trace_pair_zero (z : F) (h : ∀ a, Tr (z*a) = 0) : z = 0 := by
  apply (traceForm_nondegenerate K F).1
  exact h

end RSGPaper.QuarticPairSlices

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

noncomputable section

namespace RSGPaper.QuarticTraceSlice

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F] [Finite F]

local notation "K" => ZMod 2
local notation "Tr" => Algebra.trace (ZMod 2) F

def traceSlice (selector : K) (fields : F × F) (x y : F) : K :=
  selector * Tr (fields.1*x*y + fields.2*x^2*y)

private theorem bit_cases (b : K) : b=0 ∨ b=1 := by revert b; decide

private theorem square_add (a b : F) : (a+b)^2 = a^2+b^2 := by
  calc
    _ = a^2+b^2+(a*b+a*b) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

def fieldInputs (s : K) (x y : F) : F × F →ₗ[K] K where
  toFun fields := traceSlice s fields x y
  map_add' p q := by
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    have eq : (p₁+q₁)*x*y + (p₂+q₂)*x^2*y =
        (p₁*x*y+p₂*x^2*y)+(q₁*x*y+q₂*x^2*y) := by ring
    change s*Tr ((p₁+q₁)*x*y + (p₂+q₂)*x^2*y) =
      s*Tr (p₁*x*y+p₂*x^2*y) + s*Tr (q₁*x*y+q₂*x^2*y)
    rw [eq,map_add,mul_add]
  map_smul' a p := by
    rcases bit_cases a with rfl | rfl <;> simp [traceSlice]

def firstCore (s : K) (fields : F × F) (y : F) : F →ₗ[K] K where
  toFun x := traceSlice s fields x y
  map_add' x z := by
    have eq : fields.1*(x+z)*y+fields.2*(x+z)^2*y =
        (fields.1*x*y+fields.2*x^2*y)+(fields.1*z*y+fields.2*z^2*y) := by
      rw [square_add]
      ring
    unfold traceSlice
    rw [eq,map_add,mul_add]
  map_smul' a x := by
    rcases bit_cases a with rfl | rfl <;> simp [traceSlice]

def secondCore (s : K) (fields : F × F) (x : F) : F →ₗ[K] K where
  toFun y := traceSlice s fields x y
  map_add' y z := by
    have eq : fields.1*x*(y+z)+fields.2*x^2*(y+z) =
        (fields.1*x*y+fields.2*x^2*y)+(fields.1*x*z+fields.2*x^2*z) := by ring
    unfold traceSlice
    rw [eq,map_add,mul_add]
  map_smul' a y := by
    rcases bit_cases a with rfl | rfl <;> simp [traceSlice]

end RSGPaper.QuarticTraceSlice

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticSliceRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticTraceSlice

variable {side : ℕ}

theorem named_entry (p : Potential side) (i j l q : DataIndex side)
    (ij : i ≠ j) (il : i ≠ l) (iq : i ≠ q) (jl : j ≠ l) (jq : j ≠ q) (lq : l ≠ q) :
    form p (named i) (named j) (named l) (named q) =
      p (({i,q,l,j} : Finset (DataIndex side)).map (index side).toEmbedding) := by
  unfold named
  rw [basis_entry,if_pos ⟨
    fun eq => ij ((index side).injective eq),
    fun eq => il ((index side).injective eq),
    fun eq => iq ((index side).injective eq),
    fun eq => jl ((index side).injective eq),
    fun eq => jq ((index side).injective eq),
    fun eq => lq ((index side).injective eq)⟩]
  simp [Finset.map_insert]

def copy (p : Pair) (squared : Bool) : FieldAt side →ₗ[Bit] Data side :=
  (coreBasis side).constr Bit (fun i => named (auxiliary p squared i))

theorem core_basis (g : Group) (i : Fin (side+1)) :
    core g (coreBasis side i) = named (.inl (g,i)) := by
  simp [core]

theorem copy_basis (p : Pair) (squared : Bool) (i : Fin (side+1)) :
    copy p squared (coreBasis side i) = named (auxiliary p squared i) := by
  simp [copy]

private theorem four_coordinates (p : Potential side) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (term : SliceTerm side) :
    form p (named (auxiliary term.allocation term.squared term.aux)) (named (leftCore term))
      (named (rightCore term)) (named (selector term.allocation)) = traceValue term := by
  have left_ne : leftCore term ≠ rightCore term := by
    intro same
    exact (ne_of_lt (opposite term.allocation).property) (congrArg dataGroup same)
  rw [named_entry p _ _ _ _ (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) left_ne (by intro h; cases h) (by intro h; cases h)]
  have sets : ({auxiliary term.allocation term.squared term.aux,selector term.allocation,
      rightCore term,leftCore term} : Finset (DataIndex side)) = sliceSupport term := by
    ext i
    simp [sliceSupport,or_left_comm,or_comm]
  rw [sets,entries _ (slice_card term),slice_read]

def copies (squared : Bool) : FieldAt side →ₗ[Bit] FieldAt side × FieldAt side :=
  if squared then LinearMap.inr _ _ _ else LinearMap.inl _ _ _

theorem copies_apply (squared : Bool) (z : FieldAt side) :
    copies squared z = if squared then (0,z) else (z,0) := by
  cases squared <;> rfl

theorem trace_basis (term : SliceTerm side) :
    traceSlice 1 (copies term.squared (coreBasis side term.aux)) (coreBasis side term.left)
      (coreBasis side term.right) = traceValue term := by
  unfold traceValue
  rw [copies_apply]
  cases term.squared <;> simp [traceSlice]

theorem slice_form (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool) (z x y : FieldAt side) :
    form p (copy allocation squared z) (core (opposite allocation).val.1 x)
      (core (opposite allocation).val.2 y) (named (selector allocation)) =
      traceSlice 1 (copies squared z) x y := by
  let A := copy (side := side) allocation squared
  let X := core (side := side) (opposite allocation).val.1
  let Y := core (side := side) (opposite allocation).val.2
  let s := named (selector (side := side) allocation)
  let b := coreBasis side
  have on_left (i j : Fin (side+1)) :
      (secondForm p degree (A (b i)) (X (b j)) s).comp Y =
        secondCore 1 (copies squared (b i)) (b j) := by
    apply b.ext
    intro l
    change form p (A (b i)) (Y (b l)) (X (b j)) s =
      traceSlice 1 (copies squared (b i)) (b j) (b l)
    rw [form_swap_inputs,show A (b i) = _ by exact copy_basis allocation squared i,
      show X (b j) = _ by exact core_basis _ j,show Y (b l) = _ by exact core_basis _ l]
    exact (four_coordinates p weight entries ⟨allocation,squared,i,j,l⟩).trans
      (trace_basis ⟨allocation,squared,i,j,l⟩).symm
  have on_core (i : Fin (side+1)) :
      (secondForm p degree (A (b i)) (Y y) s).comp X = firstCore 1 (copies squared (b i)) y := by
    apply b.ext
    intro j
    exact (form_swap_inputs p _ _ _ _).trans (DFunLike.congr_fun (on_left i j) y)
  have on_aux : (firstForm p (X x) (Y y) s).comp A = (fieldInputs 1 x y).comp (copies squared) := by
    apply b.ext
    intro i
    exact DFunLike.congr_fun (on_core i) x
  exact DFunLike.congr_fun on_aux z

end RSGPaper.QuarticSliceRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticSliceIsolation

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

theorem has_selector (t : SliceTerm side) (p : Pair) :
    selector p ∈ sliceSupport t ↔ p = t.allocation := by
  simp [sliceSupport,selector,auxiliary,leftCore,rightCore]

theorem has_copy (t : SliceTerm side) (p : Pair) (squared : Bool) (i : Fin (side+1)) :
    auxiliary p squared i ∈ sliceSupport t ↔ p = t.allocation ∧ squared = t.squared ∧ i = t.aux := by
  simp [sliceSupport,selector,auxiliary,leftCore,rightCore]

theorem has_core (t : SliceTerm side) (g : Group) (i : Fin (side+1)) :
    (Sum.inl (g,i) : DataIndex side) ∈ sliceSupport t ↔
      (g = (opposite t.allocation).val.1 ∧ i = t.left) ∨
      (g = (opposite t.allocation).val.2 ∧ i = t.right) := by
  simp [sliceSupport,selector,auxiliary,leftCore,rightCore]

theorem named_aux_entry_zero (p : Potential side) (weight : Slot side → Bit) (entries : QuarticEntries p weight)
    (i j l : DataIndex side) (aux : Pair ⊕ (Pair × Bool × Fin (side+1)))
    (absent : ∀ t : SliceTerm side, sliceSupport t ≠ {i,.inr aux,l,j}) :
    form p (named i) (named j) (named l) (named (.inr aux)) = 0 := by
  classical
  by_cases distinct : i ≠ j ∧ i ≠ l ∧ i ≠ .inr aux ∧ j ≠ l ∧ j ≠ .inr aux ∧ l ≠ .inr aux
  · obtain ⟨ij,il,ip,jl,jp,lp⟩ := distinct
    let S : Finset (DataIndex side) := {i,.inr aux,l,j}
    have card : S.card = 4 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem (by simp [ij,il,ip]),
        Finset.card_insert_of_notMem (by simp [Ne.symm lp,Ne.symm jp]),
        Finset.card_insert_of_notMem (by simp [Ne.symm jl]),Finset.card_singleton]
    have not_real : ∀ slot : Slot side, realSupport slot ≠ S := by
      intro slot equal
      have in_set : (.inr aux : DataIndex side) ∈ realSupport slot := by rw [equal]; simp [S]
      obtain ⟨g,_,equal⟩ := Finset.mem_image.mp in_set
      cases equal
    have not_cubic : S ≠ polarityTags side := by
      intro eq
      have h := congrArg Finset.card eq
      rw [card,polarity_card] at h
      omega
    rw [named_entry p i j l (.inr aux) ij il ip jl jp lp,entries S card,
      channelCoefficients,fixedCubic,if_neg not_cubic,fixed_vanishes absent,real_vanishes weight not_real]
    simp
  · have not_distinct : ¬ (index side i ≠ index side j ∧ index side i ≠ index side l ∧
        index side i ≠ index side (.inr aux) ∧ index side j ≠ index side l ∧
        index side j ≠ index side (.inr aux) ∧ index side l ≠ index side (.inr aux)) := by
      rintro ⟨ij,il,ip,jl,jp,lp⟩
      exact distinct ⟨fun e => ij (congrArg (index side) e),fun e => il (congrArg (index side) e),
        fun e => ip (congrArg (index side) e),fun e => jl (congrArg (index side) e),
        fun e => jp (congrArg (index side) e),fun e => lp (congrArg (index side) e)⟩
    unfold named
    rw [basis_entry,if_neg not_distinct]

theorem named_entry_zero (p : Potential side) (weight : Slot side → Bit) (entries : QuarticEntries p weight)
    (i j l : DataIndex side) (allocation : Pair)
    (absent : ∀ t : SliceTerm side, sliceSupport t ≠ {i,selector allocation,l,j}) :
    form p (named i) (named j) (named l) (named (selector allocation)) = 0 :=
  named_aux_entry_zero p weight entries i j l (.inl allocation) absent

theorem slice_entry_zero_outside_pair (p : Potential side) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (i : DataIndex side) (allocation : Pair) (squared : Bool)
    (a x : Fin (side+1)) (g : Group) (h :
      ¬ ((g = (opposite allocation).val.1 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.2,y)) ∨
         (g = (opposite allocation).val.2 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.1,y)))) :
    form p (named i) (named (.inl (g,x))) (named (auxiliary allocation squared a)) (named (selector allocation)) = 0 := by
  apply named_entry_zero p weight entries
  intro t equal
  have allocated : t.allocation = allocation := by
    have seen := show selector allocation ∈ sliceSupport t from by rw [equal]; simp
    exact ((has_selector t allocation).mp seen).symm
  have core_mem : (Sum.inl (g,x) : DataIndex side) ∈ sliceSupport t := by rw [equal]; simp
  have options := (has_core t g x).mp core_mem
  rw [allocated] at options
  rcases options with ⟨left,indexEq⟩ | ⟨right,indexEq⟩
  · apply h
    refine Or.inl ⟨left,t.right,?_⟩
    have opposite_mem : rightCore t ∈ ({i,selector allocation,auxiliary allocation squared a,.inl (g,x)} :
        Finset (DataIndex side)) := equal ▸ (by simp [sliceSupport])
    have unlike : (opposite allocation).val.2 ≠ g := by
      rw [left]
      exact (ne_of_lt (opposite allocation).property).symm
    have seen : (.inl ((opposite allocation).val.2,t.right) : DataIndex side) = i := by
      simpa [rightCore,allocated,selector,auxiliary,unlike] using opposite_mem
    exact seen.symm
  · apply h
    refine Or.inr ⟨right,t.left,?_⟩
    have opposite_mem : leftCore t ∈ ({i,selector allocation,auxiliary allocation squared a,.inl (g,x)} :
        Finset (DataIndex side)) := equal ▸ (by simp [sliceSupport])
    have unlike : (opposite allocation).val.1 ≠ g := by
      rw [right]
      exact ne_of_lt (opposite allocation).property
    have seen : (.inl ((opposite allocation).val.1,t.left) : DataIndex side) = i := by
      simpa [leftCore,allocated,selector,auxiliary,unlike] using opposite_mem
    exact seen.symm

theorem cross_core_zero (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (i : DataIndex side) (allocation : Pair) (squared : Bool)
    (g : Group) (x z : FieldAt side) (h :
      ¬ ((g = (opposite allocation).val.1 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.2,y)) ∨
         (g = (opposite allocation).val.2 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.1,y)))) :
    form p (named i) (core g x) (copy allocation squared z) (named (selector allocation)) = 0 := by
  let s := named (selector (side := side) allocation)
  let C := core (side := side) g
  let A := copy (side := side) allocation squared
  let B := coreBasis side
  have inner (j : Fin (side+1)) : (secondForm p degree (named i) (C (B j)) s).comp A = 0 := by
    apply B.ext
    intro k
    change form p (named i) (A (B k)) (C (B j)) s = 0
    rw [form_swap_inputs p,show C (B j) = _ by exact core_basis g j,show A (B k) = _ by exact copy_basis allocation squared k]
    exact slice_entry_zero_outside_pair p weight entries i allocation squared k j g h
  have outer : (secondForm p degree (named i) (A z) s).comp C = 0 := by
    apply B.ext
    intro j
    have eq := DFunLike.congr_fun (inner j) z
    exact (form_swap_inputs p _ _ _ _).trans eq
  exact DFunLike.congr_fun outer x

end RSGPaper.QuarticSliceIsolation

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCoreCoordinates

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

def coreRead (g : Group) (i : DataIndex side) : FieldAt side →ₗ[Bit] Bit :=
  match i with
  | .inl (h,j) => if h = g then (coreBasis side).dualBasis j else 0
  | .inr _ => 0

theorem read_named (i j : DataIndex side) : named i (index side j) = if i = j then 1 else 0 := by
  unfold named
  simp [indicator,eq_comm]

theorem read_core (g : Group) (i : DataIndex side) (x : FieldAt side) :
    core g x (index side i) = coreRead g i x := by
  let B := coreBasis side
  have same : (LinearMap.proj (index side i)).comp (core g) = coreRead g i := by
    apply B.ext
    intro q
    change core g (B q) (index side i) = coreRead g i (B q)
    rw [core_basis,read_named]
    rcases i with ⟨h,j⟩ | aux
    · by_cases same : h = g
      · subst h
        simp [coreRead,B,Finsupp.single_apply]
      · simp [coreRead,Ne.symm same,same]
    · simp [coreRead]
  exact DFunLike.congr_fun same x

def dualField (side : ℕ) : FieldAt side ≃ₗ[Bit] FieldAt side :=
  ((Algebra.traceForm Bit (FieldAt side)).toDual
    (traceForm_nondegenerate Bit (FieldAt side))).trans
    ((dualCoordinates (side+1) (Nat.succ_ne_zero side)).symm.trans
      (coordinates (side+1) (Nat.succ_ne_zero side)))

def dualCore (g : Group) : FieldAt side →ₗ[Bit] Data side :=
  (core g).comp (dualField side).toLinearMap

theorem dual_repr (x : FieldAt side) (i : Fin (side+1)) :
    (coreBasis side).dualBasis i (dualField side x) =
      Algebra.trace Bit (FieldAt side) (x * coreBasis side i) := by
  let B := coreBasis side
  let f := (Algebra.traceForm Bit (FieldAt side)).toDual (traceForm_nondegenerate Bit (FieldAt side)) x
  let v := (dualCoordinates (side+1) (Nat.succ_ne_zero side)).symm f
  have rhs : f (B i) = Algebra.trace Bit (FieldAt side) (x * B i) := rfl
  have read_repr := congrFun (B.equivFun.apply_symm_apply v) i
  change B.dualBasis i (B.equivFun.symm v) = _
  rw [Module.Basis.dualBasis_apply,show B.repr (B.equivFun.symm v) i = v i from read_repr]
  change (B.dualBasis.repr f) i = _
  exact (Module.Basis.dualBasis_repr B f i).trans rhs

theorem dual_read (g h : Group) (x : FieldAt side) (i : Fin (side+1)) :
    dualCore g x (index side (.inl (h,i))) =
      if h = g then Algebra.trace Bit (FieldAt side) (x*coreBasis side i) else 0 := by
  change core g (dualField side x) (index side (.inl (h,i))) = _
  rw [read_core,coreRead]
  split
  · exact dual_repr x i
  · rfl

theorem dual_off_core (g : Group) (x : FieldAt side)
    (i : Pair ⊕ (Pair × Bool × Fin (side+1))) :
    dualCore g x (index side (.inr i)) = 0 := by
  change core g (dualField side x) (index side (.inr i)) = _
  rw [read_core]
  rfl

end RSGPaper.QuarticCoreCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1950000

noncomputable section

namespace RSGPaper.QuarticSlicePairTensor

open BooleanMonomials
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead
open QuarticSliceIsolation
open QuarticCoreCoordinates

variable {side : ℕ}

def traceRoot (x : FieldAt side) : FieldAt side :=
  (Equiv.ofBijective (fun a : FieldAt side => a^2) QuarticField.frobenius_square).symm x

theorem traceRoot_pow (x : FieldAt side) : (traceRoot x)^2 = x :=
  (Equiv.ofBijective (fun a : FieldAt side => a^2) QuarticField.frobenius_square).apply_symm_apply x

def leftValue (squared : Bool) (z y : FieldAt side) : FieldAt side :=
  if squared then traceRoot (z*y) else z*y

def rightValue (squared : Bool) (z x : FieldAt side) : FieldAt side :=
  if squared then z*x^2 else z*x

theorem contraction_left (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool)
    (i : Fin (side+1)) (z y : FieldAt side) :
    form p (named (.inl ((opposite allocation).val.1,i))) (core (opposite allocation).val.2 y)
      (copy allocation squared z) (named (selector allocation)) =
      Algebra.trace Bit (FieldAt side) (leftValue squared z y * coreBasis side i) := by
  rw [form_swap_inputs p,form_swap p degree,← core_basis]
  rw [slice_form p degree weight entries,QuarticSliceRead.copies_apply]
  cases squared
  · simp [QuarticTraceSlice.traceSlice,leftValue]
    congr 1
    ring
  · simp [QuarticTraceSlice.traceSlice,leftValue]
    calc
      _ = Algebra.trace Bit (FieldAt side) (((traceRoot (z*y))*coreBasis side i)^2) := by
        congr 1
        rw [mul_pow,traceRoot_pow]
        ring
      _ = _ := QuarticField.trace_square _

theorem contraction_right (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool)
    (i : Fin (side+1)) (z x : FieldAt side) :
    form p (named (.inl ((opposite allocation).val.2,i))) (core (opposite allocation).val.1 x)
      (copy allocation squared z) (named (selector allocation)) =
      Algebra.trace Bit (FieldAt side) (rightValue squared z x * coreBasis side i) := by
  rw [form_swap_inputs p,form_swap p degree,form_swap_inputs p,← core_basis]
  rw [slice_form p degree weight entries,QuarticSliceRead.copies_apply]
  cases squared <;> simp [QuarticTraceSlice.traceSlice,rightValue]

theorem from_core (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool)
    (u : Group → FieldAt side) (z : FieldAt side) :
    tensor p (coreVectors u) (copy allocation squared z) (named (selector allocation)) =
      dualCore (opposite allocation).val.1 (leftValue squared z (u (opposite allocation).val.2)) +
      dualCore (opposite allocation).val.2 (rightValue squared z (u (opposite allocation).val.1)) := by
  classical
  let l := (opposite allocation).val.1
  let r := (opposite allocation).val.2
  have lr : l ≠ r := ne_of_lt (opposite allocation).property
  let A := copy (side := side) allocation squared z
  let s := named (selector (side := side) allocation)
  have coordinate (i : DataIndex side) :
      tensor p (coreVectors u) A s (index side i) = ∑ g, form p (named i) (core g (u g)) A s := by
    change (linearFirst p degree A s (coreVectors u)) (index side i) = _
    rw [coreVectors,map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro g _
    change tensor p (core g (u g)) A s (index side i) =
      CubicGauge.dot (CubicGauge.e (index side i)) (tensor p (core g (u g)) A s)
    exact (dot_basis _ _).symm
  ext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  change tensor p (coreVectors u) A s (index side i) =
      (dualCore l (leftValue squared z (u r))) (index side i) +
      (dualCore r (rightValue squared z (u l))) (index side i)
  rw [coordinate]
  rcases i with ⟨g,k⟩ | i
  · by_cases at_left : g = l
    · subst g
      rw [Finset.sum_eq_single r]
      · simpa [dual_read,lr] using contraction_left p degree weight entries allocation squared k z (u r)
      · intro g _ distinct
        apply cross_core_zero p degree weight entries
        rintro (⟨_,idx,eq⟩ | ⟨at_right,_⟩)
        · exact lr (Prod.mk.inj (Sum.inl.inj eq)).1
        · exact distinct at_right
      · simp
    · by_cases at_right : g = r
      · subst g
        rw [Finset.sum_eq_single l]
        · simpa [dual_read,lr,Ne.symm lr] using contraction_right p degree weight entries allocation squared k z (u l)
        · intro g _ distinct
          apply cross_core_zero p degree weight entries
          rintro (⟨at_left,_⟩ | ⟨_,idx,eq⟩)
          · exact distinct at_left
          · exact lr (Prod.mk.inj (Sum.inl.inj eq)).1.symm
        · simp
      · rw [dual_read,dual_read,if_neg at_left,if_neg at_right,add_zero]
        apply Finset.sum_eq_zero
        intro g' _
        apply cross_core_zero p degree weight entries
        rintro (⟨_,idx,eq⟩ | ⟨_,idx,eq⟩)
        · exact at_right (Prod.mk.inj (Sum.inl.inj eq)).1
        · exact at_left (Prod.mk.inj (Sum.inl.inj eq)).1
  · rw [dual_off_core,dual_off_core,add_zero]
    apply Finset.sum_eq_zero
    intro g _
    apply cross_core_zero p degree weight entries
    rintro (⟨_,idx,eq⟩ | ⟨_,idx,eq⟩) <;> cases eq

end RSGPaper.QuarticSlicePairTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticFieldOutputs

open QuarticPairSlices

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F] [Finite F]

local notation "K" => ZMod 2

theorem field_outputs (larger : ∃ x : F, x ≠ 0 ∧ x ≠ 1) :
    Submodule.span K {p : F × F | ∃ x y : F, p = (x*y,x^2*y)} = ⊤ := by
  let S : Submodule K (F × F) := Submodule.span K {p | ∃ x y : F, p = (x*y,x^2*y)}
  change S = _
  apply top_unique
  intro z _
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S z).mp
  intro ℓ hℓ
  obtain ⟨α,β,rfl⟩ := form_surjective ℓ
  have h := (Submodule.mem_dualAnnihilator (W := S) (form α β)).mp hℓ
  have vanishes (x : F) : α*x + β*x^2 = 0 := by
    apply trace_pair_zero
    intro y
    have one := h (x*y,x^2*y) (Submodule.subset_span ⟨x,y,rfl⟩)
    rw [form_read] at one
    rwa [add_mul, mul_assoc, mul_assoc]
  have one := vanishes (1 : F)
  simp only [one_pow,mul_one] at one
  have same : α = β := by
    have neg := eq_neg_of_add_eq_zero_left one
    simpa only [CharTwo.neg_eq] using neg
  obtain ⟨a,ha,bound⟩ := larger
  have multiplier : a+a^2 ≠ 0 := by
    have sign : a+1 ≠ 0 := by
      intro gone
      exact bound (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left gone)
    have combine : a+a^2 = a*(a+1) := by ring
    rw [combine]
    exact mul_ne_zero ha sign
  have gone := vanishes a
  rw [same, ← mul_add] at gone
  have βzero := (mul_eq_zero.mp gone).resolve_right multiplier
  have αzero := same.trans βzero
  rcases z with ⟨x,y⟩
  simp [form_read,αzero,βzero]

end RSGPaper.QuarticFieldOutputs

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticDataSpan

open BooleanMonomials
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticSlicePairTensor
open QuarticCoreCoordinates

variable {side : ℕ}

def derivatives (p : Potential side) : Submodule Bit (Data side) :=
  Submodule.span Bit {z | ∃ a b c, z = tensor p a b c}

theorem core_output (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (z : FieldAt side) :
    dualCore (opposite allocation).val.1 z ∈ derivatives p ∧
      dualCore (opposite allocation).val.2 z ∈ derivatives p := by
  let i := (opposite allocation).val.1
  let j := (opposite allocation).val.2
  have ne : i ≠ j := ne_of_lt (opposite allocation).property
  constructor
  · apply Submodule.subset_span
    let u : Group → FieldAt side := Pi.single j 1
    refine ⟨coreVectors u,copy allocation false z,named (selector allocation),?_⟩
    rw [from_core p degree weight entries allocation false u z]
    have reads : u i = 0 ∧ u j = 1 := ⟨Pi.single_eq_of_ne ne _,Pi.single_eq_same _ _⟩
    change _ = dualCore i (z*u j)+dualCore j (z*u i)
    rw [reads.1,reads.2,mul_one,mul_zero,map_zero,add_zero]
  · apply Submodule.subset_span
    let u : Group → FieldAt side := Pi.single i 1
    refine ⟨coreVectors u,copy allocation false z,named (selector allocation),?_⟩
    rw [from_core p degree weight entries allocation false u z]
    have reads : u i = 1 ∧ u j = 0 := ⟨Pi.single_eq_same _ _,Pi.single_eq_of_ne (Ne.symm ne) _⟩
    change _ = dualCore i (z*u j)+dualCore j (z*u i)
    rw [reads.1,reads.2,mul_one,mul_zero,map_zero,zero_add]

theorem core_basis_output (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (g : Group) (i : Fin (side+1)) :
    named (.inl (g,i)) ∈ derivatives p := by
  have allocations : ∀ g : Group, ∃ a : Pair, g = (opposite a).val.1 ∨ g = (opposite a).val.2 := by decide
  obtain ⟨allocation,left|right⟩ := allocations g
  · obtain ⟨z,h⟩ := (dualField side).surjective (coreBasis side i)
    have out := (core_output p degree weight entries allocation z).1
    change core (opposite allocation).val.1 (dualField side z) ∈ _ at out
    rw [h,core_basis,← left] at out
    exact out
  · obtain ⟨z,h⟩ := (dualField side).surjective (coreBasis side i)
    have out := (core_output p degree weight entries allocation z).2
    change core (opposite allocation).val.2 (dualField side z) ∈ _ at out
    rw [h,core_basis,← right] at out
    exact out

end RSGPaper.QuarticDataSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticSelectorSpan

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticSliceIsolation
open QuarticCoreCoordinates

variable {side : ℕ}

theorem field_inputs_zero (p : Potential side) (degree : HomogeneousBound p) (t : Data side)
    (A B C : FieldAt side →ₗ[Bit] Data side)
    (vanishes : ∀ i j l : Fin (side+1),
      form p t (A (coreBasis side i)) (B (coreBasis side j)) (C (coreBasis side l)) = 0)
    (x y z : FieldAt side) : form p t (A x) (B y) (C z) = 0 := by
  let basis := coreBasis side
  have first_two (i j : Fin (side+1)) :
      (secondForm p degree t (A (basis i)) (B (basis j))).comp C = 0 := by
    apply basis.ext
    intro l
    change form p t (C (basis l)) (A (basis i)) (B (basis j)) = 0
    exact (form_cycle_inputs p _ _ _ _).symm.trans (vanishes i j l)
  have first (i : Fin (side+1)) : (secondForm p degree t (A (basis i)) (C z)).comp B = 0 := by
    apply basis.ext
    intro j
    change form p t (B (basis j)) (A (basis i)) (C z) = 0
    rw [form_swap_inputs p,form_cycle_inputs p]
    exact DFunLike.congr_fun (first_two i j) z
  have all : (secondForm p degree t (B y) (C z)).comp A = 0 := by
    apply basis.ext
    intro i
    exact (form_swap_inputs p _ _ _ _).trans (DFunLike.congr_fun (first i) y)
  exact DFunLike.congr_fun all x

theorem outside_selector_basis (p : Potential side) (weight : Slot side → Bit) (entries : QuarticEntries p weight)
    (allocation : Pair) (i : DataIndex side) (outside : i ≠ selector allocation)
    (left right aux : Fin (side+1)) :
    form p (named i) (named (.inl ((opposite allocation).val.1,left)))
      (named (.inl ((opposite allocation).val.2,right))) (named (auxiliary allocation false aux)) = 0 := by
  apply named_aux_entry_zero p weight entries
  intro t eq
  have aux_member : auxiliary allocation false aux ∈ sliceSupport t := by rw [eq]; simp [auxiliary]
  have same : allocation = t.allocation := ((has_copy t allocation false aux).mp aux_member).1
  have sel : selector (side := side) allocation ∈ sliceSupport t := (has_selector t allocation).mpr same
  rw [eq] at sel
  have observed : selector (side := side) allocation = i := by
    simpa [selector,auxiliary] using sel
  exact outside observed.symm

theorem isolated_selector (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (x y z : FieldAt side) :
    tensor p (core (opposite allocation).val.1 x) (core (opposite allocation).val.2 y) (copy allocation false z) =
      Algebra.trace Bit (FieldAt side) (z*x*y) • named (selector allocation) := by
  let X := core (side := side) (opposite allocation).val.1 x
  let Y := core (side := side) (opposite allocation).val.2 y
  let Z := copy (side := side) allocation false z
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  have coord : tensor p X Y Z (index side i) = form p (named i) X Y Z := (dot_basis _ _).symm
  change tensor p X Y Z (index side i) = Algebra.trace Bit (FieldAt side) (z*x*y) * named (selector allocation) (index side i)
  rw [coord,read_named]
  by_cases selected : i = selector allocation
  · subst i
    rw [if_pos rfl,mul_one,form_cycle_inputs p,form_swap p degree]
    rw [← form_cycle_inputs p Z X Y (named (selector allocation))]
    rw [show Z = copy allocation false z from rfl,show X = core (opposite allocation).val.1 x from rfl,
      show Y = core (opposite allocation).val.2 y from rfl,
      slice_form p degree weight entries,QuarticSliceRead.copies_apply]
    simp [QuarticTraceSlice.traceSlice]
  · rw [if_neg (Ne.symm selected),mul_zero]
    apply field_inputs_zero p degree (named i)
    intro l r c
    rw [core_basis,core_basis,copy_basis]
    exact outside_selector_basis p weight entries allocation i selected l r c

theorem trace_one (side : ℕ) : ∃ z : FieldAt side, Algebra.trace Bit (FieldAt side) z = 1 := by
  classical
  by_contra h
  have zero (z : FieldAt side) : Algebra.trace Bit (FieldAt side) z = 0 := by
    have bit : ∀ b : Bit, b=0 ∨ b=1 := by decide
    exact (bit _).resolve_right (fun one => h ⟨z,one⟩)
  have fail : (1 : FieldAt side) = 0 := by
    apply QuarticPairSlices.trace_pair_zero
    intro z
    rw [one_mul,zero]
  exact one_ne_zero fail

theorem selector_basis_output (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) :
    named (selector allocation) ∈ QuarticDataSpan.derivatives p := by
  obtain ⟨z,one⟩ := trace_one side
  apply Submodule.subset_span
  refine ⟨core (opposite allocation).val.1 1,core (opposite allocation).val.2 1,copy allocation false z,?_⟩
  rw [isolated_selector p degree weight entries,mul_one,mul_one,one,one_smul]

end RSGPaper.QuarticSelectorSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticCopySpan

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticSliceIsolation
open QuarticCoreCoordinates

variable {side : ℕ}

def dualCopy (p : Pair) (squared : Bool) : FieldAt side →ₗ[Bit] Data side :=
  (copy p squared).comp (dualField side).toLinearMap

def fieldRow (p : Pair) (squared : Bool) (i : DataIndex side) : FieldAt side →ₗ[Bit] Bit :=
  match i with
  | .inr (.inr (q,b,j)) => if q = p ∧ b = squared then (coreBasis side).dualBasis j else 0
  | _ => 0

theorem read_copy (p : Pair) (squared : Bool) (i : DataIndex side) (x : FieldAt side) :
    copy p squared x (index side i) = fieldRow p squared i x := by
  let B := coreBasis side
  have same : (LinearMap.proj (index side i)).comp (copy p squared) = fieldRow p squared i := by
    apply B.ext
    intro j
    change copy p squared (B j) (index side i) = fieldRow p squared i (B j)
    rw [copy_basis,read_named]
    rcases i with core | (sel | ⟨q,b,k⟩)
    · simp [auxiliary,fieldRow]
    · simp [auxiliary,fieldRow]
    · by_cases q = p
      · subst q
        by_cases sq : b = squared
        · subst b
          simp [auxiliary,fieldRow,B,Finsupp.single_apply]
        · simp [auxiliary,fieldRow,sq,Ne.symm sq]
      · rename_i alloc
        simp [auxiliary,fieldRow,alloc,Ne.symm alloc]
  exact DFunLike.congr_fun same x

theorem dual_copy_member (p q : Pair) (squared b : Bool) (i : Fin (side+1)) (x : FieldAt side) :
    dualCopy p squared x (index side (auxiliary q b i)) =
      if q = p ∧ b = squared then Algebra.trace Bit (FieldAt side) (x*coreBasis side i) else 0 := by
  change copy p squared (dualField side x) (index side (auxiliary q b i)) = _
  rw [read_copy]
  change (if q = p ∧ b = squared then (coreBasis side).dualBasis i else 0) (dualField side x) = _
  split
  · exact dual_repr x i
  · rfl

theorem output_location (p : Potential side) (weight : Slot side → Bit) (entries : QuarticEntries p weight)
    (allocation : Pair) (i : DataIndex side) (none : ¬ ∃ b j, i = auxiliary allocation b j)
    (left right : Fin (side+1)) :
    form p (named i) (named (.inl ((opposite allocation).val.1,left)))
      (named (.inl ((opposite allocation).val.2,right))) (named (selector allocation)) = 0 := by
  apply named_entry_zero p weight entries
  intro t eq
  have selector_in : selector allocation ∈ sliceSupport t := by rw [eq]; simp [selector]
  have same : allocation = t.allocation := (has_selector t allocation).mp selector_in
  have output : auxiliary t.allocation t.squared t.aux ∈ sliceSupport t := by simp [sliceSupport]
  rw [eq,← same] at output
  have at_target : auxiliary allocation t.squared t.aux = i := by
    simpa [auxiliary,selector] using output
  exact none ⟨t.squared,t.aux,at_target.symm⟩

theorem outside_output (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (i : DataIndex side)
    (none : ¬ ∃ b j, i = auxiliary allocation b j) (x y : FieldAt side) :
    form p (named i) (core (opposite allocation).val.1 x) (core (opposite allocation).val.2 y)
      (named (selector allocation)) = 0 := by
  let A := core (side := side) (opposite allocation).val.1
  let B := core (side := side) (opposite allocation).val.2
  let s := named (selector (side := side) allocation)
  let basis := coreBasis side
  have left (j : Fin (side+1)) : (secondForm p degree (named i) (A (basis j)) s).comp B = 0 := by
    apply basis.ext
    intro k
    change form p (named i) (B (basis k)) (A (basis j)) s = 0
    rw [form_swap_inputs p,show A (basis j) = _ from core_basis _ j,
      show B (basis k) = _ from core_basis _ k]
    exact output_location p weight entries allocation i none j k
  have all : (secondForm p degree (named i) (B y) s).comp A = 0 := by
    apply basis.ext
    intro j
    exact (form_swap_inputs p _ _ _ _).trans (DFunLike.congr_fun (left j) y)
  exact DFunLike.congr_fun all x

theorem isolated_copies (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (x y : FieldAt side) :
    tensor p (core (opposite allocation).val.1 x) (core (opposite allocation).val.2 y) (named (selector allocation)) =
      dualCopy allocation false (x*y)+dualCopy allocation true (x^2*y) := by
  let A := core (side := side) (opposite allocation).val.1 x
  let B := core (side := side) (opposite allocation).val.2 y
  let s := named (selector (side := side) allocation)
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  have coord : tensor p A B s (index side i) = form p (named i) A B s := (dot_basis _ _).symm
  change tensor p A B s (index side i) =
    dualCopy allocation false (x*y) (index side i)+dualCopy allocation true (x^2*y) (index side i)
  rw [coord]
  by_cases output : ∃ b j, i = auxiliary allocation b j
  · obtain ⟨b,j,rfl⟩ := output
    rw [← copy_basis,slice_form p degree weight entries,QuarticSliceRead.copies_apply,dual_copy_member,dual_copy_member]
    cases b <;> simp [QuarticTraceSlice.traceSlice,mul_assoc,mul_comm,mul_left_comm]
  · rw [outside_output p degree weight entries allocation i output]
    have entry_zero (b : Bool) (z : FieldAt side) : dualCopy allocation b z (index side i) = 0 := by
      change copy allocation b (dualField side z) (index side i) = 0
      rw [read_copy]
      rcases i with core | (sel | ⟨alloc,mode,k⟩)
      · rfl
      · rfl
      · change (if alloc = allocation ∧ mode = b then (coreBasis side).dualBasis k else 0) (dualField side z) = 0
        have not : ¬ (alloc = allocation ∧ mode = b) := by
          rintro ⟨alloc_eq,mode_eq⟩
          subst alloc
          subst mode
          exact output ⟨b,k,rfl⟩
        rw [if_neg not]
        rfl
    rw [entry_zero,entry_zero,add_zero]

theorem field_larger (side : ℕ) (positive : 0 < side) :
    ∃ x : FieldAt side, x ≠ 0 ∧ x ≠ 1 := by
  classical
  let _ := Fintype.ofFinite (FieldAt side)
  by_contra h
  push Not at h
  have contain : (Finset.univ : Finset (FieldAt side)) ⊆ {0,1} := by
    intro x _
    have sides : x = 0 ∨ x = 1 := by
      by_cases at_zero : x = 0
      · exact Or.inl at_zero
      · exact Or.inr (h x at_zero)
    simpa using sides
  have sizes := Finset.card_le_card contain
  have size : Fintype.card (FieldAt side) = 2^(side+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 (side+1) (Nat.succ_ne_zero side)
  rw [Finset.card_univ,size,Finset.card_insert_of_notMem (by simp),Finset.card_singleton] at sizes
  have big : 2^1 < 2^(side+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

def pairOutputs (p : Pair) : (FieldAt side × FieldAt side) →ₗ[Bit] Data side :=
  (dualCopy p false).comp (LinearMap.fst _ _ _) + (dualCopy p true).comp (LinearMap.snd _ _ _)

theorem aux_outputs (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (positive : 0 < side) (allocation : Pair) (z : FieldAt side × FieldAt side) :
    pairOutputs allocation z ∈ QuarticDataSpan.derivatives p := by
  let S := Submodule.span Bit {v : FieldAt side × FieldAt side | ∃ x y : FieldAt side, v = (x*y,x^2*y)}
  have le : S ≤ (QuarticDataSpan.derivatives p).comap (pairOutputs allocation) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    change pairOutputs allocation (x*y,x^2*y) ∈ QuarticDataSpan.derivatives p
    apply Submodule.subset_span
    refine ⟨core (opposite allocation).val.1 x,core (opposite allocation).val.2 y,named (selector allocation),?_⟩
    exact (isolated_copies p degree weight entries allocation x y).symm
  have member : z ∈ S := by
    change z ∈ Submodule.span Bit _
    rw [QuarticFieldOutputs.field_outputs (field_larger side positive)]
    exact Submodule.mem_top
  exact le member

theorem copy_basis_output (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (positive : 0 < side) (allocation : Pair) (squared : Bool) (j : Fin (side+1)) :
    named (auxiliary allocation squared j) ∈ QuarticDataSpan.derivatives p := by
  obtain ⟨z,reads⟩ := (dualField side).surjective (coreBasis side j)
  cases squared
  · have h := aux_outputs p degree weight entries positive allocation (z,0)
    change dualCopy allocation false z+dualCopy allocation true 0 ∈ _ at h
    rw [map_zero,add_zero] at h
    change copy allocation false (dualField side z) ∈ _ at h
    rwa [reads,copy_basis] at h
  · have h := aux_outputs p degree weight entries positive allocation (0,z)
    change dualCopy allocation false 0+dualCopy allocation true z ∈ _ at h
    rw [map_zero,zero_add] at h
    change copy allocation true (dualField side z) ∈ _ at h
    rwa [reads,copy_basis] at h

theorem data_span (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (positive : 0 < side) :
    QuarticDataSpan.derivatives p = ⊤ := by
  let B := Pi.basisFun Bit (Fin (dataWidth side))
  have has_all : Set.range B ⊆ QuarticDataSpan.derivatives p := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := (index side).surjective i
    have eq : B (index side j) = named j := by
      funext k
      simp [B,Pi.basisFun_apply,Pi.single_apply,named,indicator]
    rw [eq]
    rcases j with ⟨g,i⟩ | (allocation | ⟨allocation,squared,i⟩)
    · exact QuarticDataSpan.core_basis_output p degree weight entries g i
    · exact QuarticSelectorSpan.selector_basis_output p degree weight entries allocation
    · exact copy_basis_output p degree weight entries positive allocation squared i
  exact top_unique (B.span_eq ▸ Submodule.span_le.mpr has_all)

end RSGPaper.QuarticCopySpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

theorem lift_at (side : ℕ) (x : Data side) : read side (lift side x) = x := by
  funext i
  rw [read_at]
  let u := (blocks (dataWidth side)).symm ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0),0,0)
  change u ((layout side).dataInput i) = x i
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) u).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by
      simp [u,splitCube]

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar
open QuarticNativeCorrection

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem corrected_difference (data : ℕ) (f : Native data → Native data) (L : Native data →ₗ[Bit] Native data)
    (repr : ∀ x, f x = QuarticNativeSecond.profile data x + L x) (a x : Native data) :
    QuarticJointGuards.delta a f x = f a + nativePolar data a x := by
  unfold QuarticJointGuards.delta
  rw [repr (x+a),repr x,repr a,map_add]
  calc
    _ = (QuarticNativeSecond.profile data (x+a)+QuarticNativeSecond.profile data x)+L a + (L x+L x) := by abel
    _ = _ := by
      rw [QuarticCayley.double,add_zero]
      have base := canonical_difference data a x
      unfold QuarticJointGuards.delta at base
      rw [base]
      abel

end RSGPaper.QuarticSecondCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticNormalizationData

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticCanonicalResidual
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticSecondCorrection
open QuarticDataTensor

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem double_shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) (shape : Shape f p L) (a b x : Position side) :
    Δ a (Δ b f) x =
      (Δ a (Δ b (QuarticCanonicalData.profile p)) x,QuarticFirstPolar.polar b a,nativePolar (dataWidth side) b a) := by
  have repr : f = fun x => (QuarticCanonicalData.profile p x,firstProfile side x,
      QuarticNativeSecond.profile (dataWidth side) x+L x) := funext shape
  rw [repr]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact first_double a b x
    · let g := fun x => QuarticNativeSecond.profile (dataWidth side) x+L x
      have constant := double_of_affine (Δ b g) (g b) (nativePolar (dataWidth side) b)
        (corrected_difference (dataWidth side) g L (fun _ => rfl) b) a x
      exact constant

theorem triple_shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) (shape : Shape f p L) (degree : HomogeneousBound p)
    (a b c x : Position side) :
    Δ a (Δ b (Δ c f)) x = (tensor p (read side a) (read side b) (read side c),0,0) := by
  have h := funext (double_shape f p L shape b c)
  rw [h]
  apply Prod.ext
  · exact data_third p degree a b c x
  · apply Prod.ext
    · exact QuarticCayley.double _
    · exact QuarticCayley.double _

theorem all_data_constants_proved (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side) (z : Data side) :
    ((z,0,0) : Label side) ∈ constants S := by
  let insertData : Data side →ₗ[Bit] Label side := LinearMap.inl Bit _ _
  have spans : QuarticDataSpan.derivatives p ≤ (constants S).comap insertData := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,c,rfl⟩
    change (fun _ => (tensor p a b c,0,0)) ∈ S
    have h : Δ (lift side a) (Δ (lift side b) (Δ (lift side c) f)) = fun _ => (tensor p a b c,0,0) := by
      funext x
      rw [triple_shape f p L shape degree,lift_at,lift_at,lift_at]
    rw [← h]
    exact closed _ (closed _ (start (lift side c)) (lift side b)) (lift side a)
  rw [QuarticCopySpan.data_span p degree weight entries positive] at spans
  exact spans Submodule.mem_top

end RSGPaper.QuarticNormalizationData

end

theorem solution :
∀ {side : ℕ}
  (S :
    Submodule RSGPaper.BooleanMonomials.Bit
      (RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side)),
  RSGPaper.QuarticNormalizationData.DifferenceClosed S →
    ∀ (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
      (∀ (a : RSGPaper.QuarticLiteralDirection.Position side), RSGPaper.QuarticJointGuards.delta a f ∈ S) →
        ∀ (p : RSGPaper.BooleanMonomials.Coefficients (RSGPaper.QuarticChannelLayout.dataWidth side))
          (L :
            RSGPaper.QuarticLiteralDirection.Position side →ₗ[RSGPaper.BooleanMonomials.Bit]
              RSGPaper.QuarticLiteralDirection.Position side),
          RSGPaper.QuarticNormalizationData.Shape f p L →
            RSGPaper.QuarticDataTensor.HomogeneousBound p →
              ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
                RSGPaper.QuarticSliceRead.QuarticEntries p weight →
                  0 < side →
                    ∀ (z : RSGPaper.QuarticLiteralDirection.Data side),
                      (z, 0, 0) ∈ RSGPaper.QuarticNativeWitnessSpace.constants S := by
  exact RSGPaper.QuarticNormalizationData.all_data_constants_proved
#print axioms solution
