-- Prove2me | solution 1 for RSGPaper.chart_checker_sound
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T07:00:06.898811+00:00
-- url     : https://prove2.me/submissions/71dfc137-b17c-4b80-9daa-6c7bdb3e6c7b

import Definitions.hex_74.hex_e2.Def_rsg_paper_chart_semantics
import Theorems.hex_85.hex_10.Thm_RSGPaper_ChartLiftSolverSemantics_lifts_correct
import Theorems.hex_d7.hex_54.Thm_RSGPaper_ChartCapture_capture
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Equiv.Fin.Basic
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem number_lt : ∀ (n : ℕ) (bits : Fin n → Bool), number n bits < 2 ^ n := by
  intro n
  induction n with
  | zero => intro bits; exact Nat.zero_lt_one
  | succ n ih =>
    intro bits
    have bound := ih (fun i => bits i.succ)
    have low := toNat_le_one (bits 0)
    rw [number, pow_succ]
    omega

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

theorem number_injective (n : ℕ) : Function.Injective (number n) := by
  induction n with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro a b eq
    rw [number, number] at eq
    have la := toNat_le_one (a 0)
    have lb := toNat_le_one (b 0)
    have low : (a 0).toNat = (b 0).toNat := by omega
    have high : number n (fun i => a i.succ) = number n (fun i => b i.succ) := by omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih high) j) i
    have inject : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
    exact inject _ _ low

def bitsOf : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cases (decide (x % 2 = 1)) (bitsOf n (x / 2))

theorem number_bitsOf (n x : ℕ) (bound : x < 2 ^ n) : number n (bitsOf n x) = x := by
  induction n generalizing x with
  | zero =>
    have zero : x = 0 := by simpa using bound
    simp [number, zero]
  | succ n ih =>
    have smaller : x / 2 < 2 ^ n := by rw [pow_succ] at bound; omega
    rw [number]
    simp only [bitsOf, Fin.cases_zero, Fin.cases_succ]
    rw [ih _ smaller]
    by_cases odd : x % 2 = 1 <;> simp [odd] <;> omega

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

theorem number_false (n : ℕ) : number n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [number, ih]

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

def dot : Word → Word → Bool
  | b :: more, a :: rest => (b && a) ^^ dot more rest
  | _, _ => false

theorem dot_cons (row : Word) (a : Bool) (rest : Word) :
    dot row (a :: rest) = ((row.head?.getD false && a) ^^ dot row.tail rest) := by
  cases row <;> rfl

theorem dot_empty (row : Word) : dot row [] = false := by cases row <;> rfl

theorem dot_addRows (row pivot values : Word) :
    dot (addRows row pivot) values = (dot row values ^^ dot pivot values) := by
  induction values generalizing row pivot with
  | nil => simp [dot_empty]
  | cons v values ih =>
    cases row with
    | nil => simp [addRows, dot]
    | cons a row =>
      cases pivot with
      | nil => simp [addRows, dot]
      | cons b pivot =>
        simp only [dot, addRows, ih]
        have law : ∀ a b v d e : Bool,
            (((a ^^ b) && v) ^^ (d ^^ e)) = (((a && v) ^^ d) ^^ ((b && v) ^^ e)) := by decide
        exact law a b v _ _

def Holds (rows : List Row) (values : Word) : Prop := ∀ r ∈ rows, dot r.1 values = r.2

theorem eliminate_drop (r : Row) (a : Bool) (rest : Word) (no : first r = false) :
    dot r.1 (a :: rest) = r.2 ↔ dot (dropFirst r).1 rest = (dropFirst r).2 := by
  rw [dot_cons]
  change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔ dot r.1.tail rest = r.2
  simp [no]

theorem pivot_test (pivot : Row) (rest : Word) (yes : first pivot = true) :
    dot pivot.1 ((pivot.2 ^^ dot pivot.1.tail rest) :: rest) = pivot.2 := by
  rw [dot_cons]
  change ((first pivot && (pivot.2 ^^ dot pivot.1.tail rest)) ^^ dot pivot.1.tail rest) = pivot.2
  simp [yes]

theorem eliminateWith_correct (pivot r : Row) (a : Bool) (rest : Word)
    (yes : first pivot = true) (ok : dot pivot.1 (a :: rest) = pivot.2) :
    dot r.1 (a :: rest) = r.2 ↔ dot (eliminateWith pivot r).1 rest = (eliminateWith pivot r).2 := by
  rw [dot_cons] at ok
  change ((first pivot && a) ^^ dot pivot.1.tail rest) = pivot.2 at ok
  rw [yes, Bool.true_and] at ok
  by_cases rFirst : first r = true
  · rw [eliminateWith, if_pos rFirst, dot_addRows, dot_cons]
    change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔
      (dot r.1.tail rest ^^ dot pivot.1.tail rest) = (r.2 ^^ pivot.2)
    rw [rFirst, Bool.true_and, ← ok]
    have law : ∀ a b c d : Bool, (a ^^ b) = c ↔ (b ^^ d) = (c ^^ (a ^^ d)) := by decide
    exact law _ _ _ _
  · have off : first r = false := Bool.eq_false_iff.mpr rFirst
    rw [eliminateWith, if_neg rFirst, eliminate_drop r a rest off]

theorem can_eliminate (rows : List Row) (values : Word) :
    Holds (eliminate rows) values ↔ ∃ a : Bool, Holds rows (a :: values) := by
  unfold eliminate
  cases h : rows.find? first with
  | none =>
    have noHit (r : Row) (mem : r ∈ rows) : first r = false := Bool.eq_false_iff.mpr ((List.find?_eq_none.mp h) r mem)
    constructor
    · intro kept
      refine ⟨false, ?_⟩
      intro r mem
      exact (eliminate_drop r false values (noHit r mem)).mpr (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
      exact (eliminate_drop s a values (noHit s inside)).mp (all s inside)
  | some pivot =>
    have yes : first pivot = true := List.find?_some h
    have inside : pivot ∈ rows := List.mem_of_find?_eq_some h
    constructor
    · intro kept
      let a := pivot.2 ^^ dot pivot.1.tail values
      refine ⟨a, ?_⟩
      intro r mem
      exact (eliminateWith_correct pivot r a values yes (pivot_test pivot values yes)).mpr
        (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, member, rfl⟩ := List.mem_map.mp mem
      exact (eliminateWith_correct pivot s a values yes (all pivot inside)).mp (all s member)

/-- Column elimination preserves satisfiability and needs only one pass per variable. -/
theorem run_correct (n : ℕ) (rows : List Row) :
    run n rows = true ↔ ∃ values : Word, values.length = n ∧ Holds rows values := by
  induction n generalizing rows with
  | zero =>
    rw [run, List.all_eq_true]
    have law : ∀ b : Bool, (!b) = true ↔ false = b := by decide
    constructor
    · intro all
      refine ⟨[], rfl, ?_⟩
      intro r mem
      rw [dot_empty]
      exact (law r.2).mp (all r mem)
    · rintro ⟨values, count, all⟩ r mem
      have empty : values = [] := List.length_eq_zero_iff.mp count
      have here := all r mem
      rw [empty, dot_empty] at here
      exact (law r.2).mpr here
  | succ n ih =>
    rw [run, ih]
    constructor
    · rintro ⟨values, count, kept⟩
      obtain ⟨a, all⟩ := (can_eliminate rows values).mp kept
      exact ⟨a :: values, by simp [count], all⟩
    · rintro ⟨values, count, kept⟩
      cases values with
      | nil => simp at count
      | cons a values =>
        exact ⟨values, Nat.succ.inj count, (can_eliminate rows values).mpr ⟨a, kept⟩⟩

theorem addRows_length (a b : Word) : (addRows a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b => simp [addRows, ih, Nat.succ_max_succ]

end RSGPaper.EIGLinearSolve

end

section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel

def toBool (b : Bit) : Bool := decide (b = 1)

@[simp] theorem toBool_fromBool (b : Bool) : toBool (fromBool b) = b := by revert b; decide
@[simp] theorem fromBool_toBool (b : Bit) : fromBool (toBool b) = b := by revert b; decide
@[simp] theorem toBool_zero : toBool 0 = false := rfl
@[simp] theorem toBool_one : toBool 1 = true := rfl
@[simp] theorem fromBool_false : fromBool false = 0 := rfl

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

theorem toBool_and (a b : Bit) : toBool (a * b) = (toBool a && toBool b) := by revert a b; decide

end RSGPaper.EIGSiteChecks

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem toBool_add (a b : Bit) : toBool (a + b) = (toBool a ^^ toBool b) := by revert a b; decide

theorem dot_ofFn {n : ℕ} (a b : Bits n) :
    dot (List.ofFn (fun i => toBool (a i))) (List.ofFn (fun i => toBool (b i))) =
      toBool (∑ i : Fin n, a i * b i) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ, toBool_add, toBool_and]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]

def basis {n : ℕ} (i : Fin n) : Bits n := Pi.single i 1

theorem basis_sum {n : ℕ} (a : Bits n) : (∑ i : Fin n, a i • basis i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ different
    simp [basis, Pi.single_eq_of_ne different.symm]
  · simp

theorem apply_basis {n : ℕ} (f : Bits n →ₗ[Bit] Bit) (a : Bits n) :
    f a = ∑ i : Fin n, f (basis i) * a i := by
  conv_lhs => rw [← basis_sum a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

abbrev Equation (n : ℕ) := (Bits n →ₗ[Bit] Bit) × Bit

def row {n : ℕ} (e : Equation n) : Row :=
  (List.ofFn (fun i => toBool (e.1 (basis i))), toBool e.2)

def pack {n : ℕ} (a : Bits n) : Word := List.ofFn fun i => toBool (a i)

theorem eval_row {n : ℕ} (e : Equation n) (a : Bits n) :
    dot (row e).1 (pack a) = (row e).2 ↔ e.1 a = e.2 := by
  change dot (List.ofFn _) (List.ofFn _) = toBool e.2 ↔ _
  rw [dot_ofFn, ← apply_basis]
  exact toBool_injective.eq_iff

theorem pack_exists {n : ℕ} (a : Word) (length : a.length = n) : ∃ x : Bits n, pack x = a := by
  subst n
  refine ⟨fun i => fromBool (a.get i), ?_⟩
  simp [pack]

def solve {n : ℕ} (es : List (Equation n)) : Bool := run n (es.map row)

theorem solve_correct {n : ℕ} (es : List (Equation n)) :
    solve es = true ↔ ∃ x : Bits n, ∀ e ∈ es, e.1 x = e.2 := by
  rw [solve, run_correct]
  constructor
  · rintro ⟨a, length, accepts⟩
    obtain ⟨x, rfl⟩ := pack_exists a length
    exact ⟨x, fun e mem => (eval_row e x).mp (accepts _ (List.mem_map_of_mem mem))⟩
  · rintro ⟨x, accepts⟩
    refine ⟨pack x, List.length_ofFn, ?_⟩
    intro r mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact (eval_row e x).mpr (accepts e inside)

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

theorem boundedRange_eq (fuel : List Bool) {n : ℕ} (enough : n ≤ fuel.length) :
    boundedRange fuel n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left enough]

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open EIGBinaryAddress
open EIGSiteChecks

theorem getAddRows (xs ys : List Bool) (i : ℕ) :
    (EIGLinearSolve.addRows xs ys)[i]?.getD false = (xs[i]?.getD false ^^ ys[i]?.getD false) := by
  induction xs generalizing ys i with
  | nil => simp [EIGLinearSolve.addRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [EIGLinearSolve.addRows]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem bitsOf_testBit (n x : ℕ) (i : Fin n) : EIGBinaryAddress.bitsOf n x i = x.testBit i.val := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [EIGBinaryAddress.bitsOf]
    · rw [show (j.succ : Fin (n + 1)).val = j.val + 1 from rfl, Nat.testBit_succ]
      exact ih (x / 2) j

theorem number_testBit (n : ℕ) (xs : Fin n → Bool) (i : Fin n) : (number n xs).testBit i.val = xs i := by
  have inv := congrFun ((equiv n).symm_apply_apply xs) i
  change EIGBinaryAddress.bitsOf n (number n xs) i = _ at inv
  rwa [bitsOf_testBit] at inv

theorem number_xor (n : ℕ) (a b : Fin n → Bool) : number n (fun i => a i ^^ b i) = (number n a ^^^ number n b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases below : i < n
  · let j : Fin n := ⟨i, below⟩
    change (number n _).testBit j.val = ((number n a).testBit j.val ^^ (number n b).testBit j.val)
    rw [number_testBit, number_testBit, number_testBit]
  · have small (bits : Fin n → Bool) : number n bits < 2 ^ i :=
      (number_lt n bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
    rw [Nat.testBit_lt_two_pow (small _), Nat.testBit_lt_two_pow (small a), Nat.testBit_lt_two_pow (small b)]
    rfl

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawPositions

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericBits
open EIGNumericRuntime
open EIGSiteChecks

open QMCNumericRuntime (parser_take_poly)

theorem number_ofFn (n : ℕ) (a : Fin n → Bool) : number n a = Word.value (List.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [number, List.ofFn_succ, Word.value_cons, ih]

end RSGPaper.EIGRawPositions

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGNumericBits
open EIGRawPositions
open EIGSiteChecks
open EIGLinearSystem (toBool_add)

open scoped BigOperators

theorem xorFold_bits (xs : List Bool) (start : Bool) :
    xs.foldl (fun x y => x ^^ y) start = toBool (fromBool start + (xs.map fromBool).sum) := by
  induction xs generalizing start with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih]
    have l : fromBool (start ^^ b) = fromBool start + fromBool b := by
      apply toBool_injective
      simp [toBool_add]
    rw [l, List.map_cons, List.sum_cons, add_assoc]

end RSGPaper.EIGRawCoefficients

end

section

set_option autoImplicit false

namespace RSGPaper.AffineSolver

open EIGAmbientLabel
open EIGLinearSystem
open EIGSiteChecks (toBool)
open OAI.MetricKMedian.Binary.Automatic

theorem zeroWord_correct (fuel : Word) : zeroWord fuel = pack (0 : Bits fuel.length) := by
  apply List.ext_getElem
  · simp [zeroWord, pack]
  · intro j left right
    simp [zeroWord, pack]

theorem unit_correct (fuel : Word) (i : Fin fuel.length) : unit fuel i.val = pack (basis i) := by
  apply List.ext_getElem
  · simp [unit, pack]
  · intro j left right
    have inside : j < fuel.length := by simpa [unit] using left
    let k : Fin fuel.length := ⟨j, inside⟩
    have yes : k = i ↔ j = i.val := Fin.ext_iff
    simp only [unit, List.getElem_map, List.getElem_range, pack, List.getElem_ofFn]
    change decide (j = i.val) = toBool (basis i k)
    by_cases eq : k = i
    · simp [basis, eq, yes.mp eq]
    · have different : j ≠ i.val := fun h => eq (yes.mpr h)
      simp [basis, Pi.single_eq_of_ne eq, different]

theorem row_correct (fuel : Word) (F : Bits fuel.length →ₗ[Bit] Bit) (b : Bit) (eval : Word → Bool)
    (evaluator : ∀ x, eval (pack x) = toBool (F x + b)) :
    row fuel eval = EIGLinearSystem.row (F,b) := by
  have atZero : eval (zeroWord fuel) = toBool b := by
    rw [zeroWord_correct, evaluator, map_zero, zero_add]
  apply Prod.ext
  · change (List.range fuel.length).map (fun i => eval (unit fuel i) ^^ eval (zeroWord fuel)) =
      List.ofFn (fun i => toBool (F (basis i)))
    apply List.ext_getElem
    · simp
    · intro j left right
      have below : j < fuel.length := by simpa using left
      let i : Fin fuel.length := ⟨j, below⟩
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      change (eval (unit fuel i.val) ^^ eval (zeroWord fuel)) = toBool (F (basis i))
      rw [unit_correct, evaluator, atZero, ← toBool_add]
      have cancel : ∀ x y : Bit, x + y + y = x := by decide
      rw [cancel]
  · exact atZero

theorem test_correct {E : Type} (fuel : Word) (equations : List E)
    (value : E → Bits fuel.length →ₗ[Bit] Bit) (rhs : E → Bit) (eval : E → Word → Bool)
    (evaluator : ∀ e ∈ equations, ∀ x, eval e (pack x) = toBool (value e x + rhs e)) :
    test fuel equations eval = true ↔ ∃ x : Bits fuel.length, ∀ e ∈ equations, value e x = rhs e := by
  have lists : equations.map (fun e => row fuel (eval e)) =
      (equations.map fun e => (value e,rhs e)).map EIGLinearSystem.row := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun e inside => row_correct fuel (value e) (rhs e) (eval e) (evaluator e inside)
  rw [test, lists, ← solve, solve_correct]
  constructor
  · rintro ⟨x, ok⟩
    exact ⟨x, fun e mem => ok _ (List.mem_map_of_mem mem)⟩
  · rintro ⟨x, ok⟩
    refine ⟨x, ?_⟩
    intro e mem
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp mem
    exact ok i inside

end RSGPaper.AffineSolver

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTransporters

open RSGRecognition

section Relation

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A]

end Relation

variable {d r : ℕ}

theorem inChart_iff {V : Type} (ch : BinaryChart V) (g : Equiv.Perm V) :
    InChart ch g ↔ ∃ a f, g = perm ch a f := by
  constructor
  · rintro ⟨a, f, h⟩
    refine ⟨a, f, Equiv.ext fun x => ch.coord.injective ?_⟩
    rw [coords, ← h (ch.coord x), Equiv.symm_apply_apply]
  · rintro ⟨a, f, rfl⟩
    exact ⟨a, f, fun p => by simp⟩

end RSGPaper.ChartTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.ChartActions

open RSGRecognition
open ChartTransporters

variable {V : Type} (ch : BinaryChart V)

theorem perm_inj {a b : Pos ch.d} {f g : Profile ch.d ch.r} (eq : perm ch a f = perm ch b g) :
    a = b ∧ f = g := by
  have all (p : Pos ch.d) :
      (p + a, f p) = (p + b, g p) := by
    have h := congrArg (fun v : Equiv.Perm V => ch.coord (v (ch.coord.symm (p, 0)))) eq
    simpa only [coords, Equiv.apply_symm_apply, zero_add] using h
  refine ⟨?_, funext (fun p => congrArg Prod.snd (all p))⟩
  have h := congrArg Prod.fst (all 0)
  simpa only [zero_add] using h

theorem square (a : Pos ch.d) (f : Profile ch.d ch.r) :
    perm ch a f ^ 2 = perm ch 0 (delta a f) := by
  rw [pow_two, comp, add_self]
  rfl

theorem involution_iff (a : Pos ch.d) (f : Profile ch.d ch.r) :
    perm ch a f ^ 2 = 1 ↔ delta a f = 0 := by
  rw [square, ← identity ch]
  exact ⟨fun h => (perm_inj ch h).2, fun h => congrArg _ h⟩

theorem centralizes_iff (a : Pos ch.d) (f h : Profile ch.d ch.r) :
    perm ch a f * perm ch 0 h = perm ch 0 h * perm ch a f ↔ delta a h = 0 := by
  rw [comp, comp, add_zero, zero_add]
  have unchanged : shiftProfile ch 0 f = f := by funext x; simp [shiftProfile]
  rw [unchanged]
  have eq : h + f = f + shiftProfile ch a h ↔ h = shiftProfile ch a h := by
    rw [add_comm h f, add_right_inj]
  have derivative : delta a h = h + shiftProfile ch a h := rfl
  rw [derivative, ← add_self (shiftProfile ch a h), add_left_inj]
  refine ⟨fun h => eq.mp (perm_inj ch h).2, fun h => ?_⟩
  exact congrArg (perm ch a) (eq.mpr h)

theorem moves_iff (a : Pos ch.d) (f : Profile ch.d ch.r) (x y : V) :
    perm ch a f x = y ↔ (ch.coord y).1 = (ch.coord x).1 + a ∧
      f (ch.coord x).1 = (ch.coord x).2 + (ch.coord y).2 := by
  rw [← ch.coord.injective.eq_iff, coords, Prod.ext_iff]
  have label : (ch.coord x).2 + f (ch.coord x).1 = (ch.coord y).2 ↔
      f (ch.coord x).1 = (ch.coord x).2 + (ch.coord y).2 := by
    constructor
    · intro h
      rw [← h, ← add_assoc, add_self, zero_add]
    · intro h
      rw [h, ← add_assoc, add_self, zero_add]
  rw [label, eq_comm (a := (ch.coord x).1 + a)]

theorem fixes_iff (f : Profile ch.d ch.r) (x : V) :
    perm ch 0 f x = x ↔ f (ch.coord x).1 = 0 := by
  rw [moves_iff, add_zero, add_self]
  simp

def allowed : Subgroup (Equiv.Perm V) where
  carrier := {g | ∃ a f, g = perm ch a f}
  one_mem' := ⟨0, 0, (identity ch).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,f,rfl⟩ ⟨b,g,rfl⟩
    exact ⟨a+b,g + shiftProfile ch b f, comp ch a b f g⟩
  inv_mem' := by
    rintro _ ⟨a,f,rfl⟩
    exact ⟨a,shiftProfile ch a f,inverse ch a f⟩

theorem allowed_iff (g : Equiv.Perm V) : g ∈ allowed ch ↔ InChart ch g := (inChart_iff ch g).symm

end RSGPaper.ChartActions

end

section

set_option autoImplicit false

namespace RSGPaper.ChartParser

open RSGRecognition
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_drop_poly parser_take_poly)

theorem coordinate_correct {n : ℕ} (rows : Fin n → Word) (width : ℕ) (uniform : ∀ i, (rows i).length = width)
    (i : Fin n) :
    coordinate (List.ofFn rows).flatten width i.val = rows i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [coordinate, List.ofFn_succ, List.flatten_cons, Fin.val_zero, Nat.zero_mul, List.drop_zero]
      rw [← uniform 0, List.take_left]
    · have eq : (j.val + 1) * width = width + j.val * width := by rw [Nat.add_mul, one_mul, add_comm]
      simp only [coordinate, List.ofFn_succ, List.flatten_cons, Fin.val_succ, eq, Nat.add_comm width]
      have drop (a b : Word) (z : ℕ) : (a ++ b).drop (z + a.length) = b.drop z := by
        rw [Nat.add_comm, ← List.drop_drop, List.drop_left]
      rw [← uniform 0, drop, uniform 0]
      exact ih (fun k => rows k.succ) (fun k => uniform k.succ) j

end RSGPaper.ChartParser

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open ChartParser
open EIGNumericRuntime
open ChartTransporters
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vertices_correct : vertices data = List.range n := by
  unfold vertices
  have count : order data = n := by simp [order, read, parse_correct]
  rw [count]
  exact boundedRange_eq _ (order_le_length G isAdj ch)

private theorem power_width (w : RSGRecognition.Word) (a : ℕ) (fit : a ≤ w.length) :
    powerPrefix w a = 2 ^ a := by
  simp [powerPrefix, powerOfTwo_value, Nat.min_eq_left fit]

theorem positions_correct : positions data = List.range (2 ^ ch.d) := by
  have count : d data = ch.d := by simp [d, read, parse_correct]
  have below : 2 ^ ch.d ≤ n := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ch.d ch.r)).trans_eq
      (ChartTime.chart_card ch).symm
  have width : ch.d ≤ (fuel data).length := Nat.lt_two_pow_self.le.trans (below.trans (order_le_length G isAdj ch))
  rw [positions, count, power_width _ _ width]
  exact boundedRange_eq _ (below.trans (order_le_length G isAdj ch))

theorem labels_correct : labels data = List.range (2 ^ ch.r) := by
  have count : r data = ch.r := by simp [r, read, parse_correct]
  have below : 2 ^ ch.r ≤ n := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left ch.r ch.d)).trans_eq
      (ChartTime.chart_card ch).symm
  have width : ch.r ≤ (fuel data).length := Nat.lt_two_pow_self.le.trans (below.trans (order_le_length G isAdj ch))
  rw [labels, count, power_width _ _ width]
  exact boundedRange_eq _ (below.trans (order_le_length G isAdj ch))

theorem coordinates_correct (v : Fin n) :
    coordinateWord data v.val = RSGPaper.bitsOf (ch.coord v).1 ++ RSGPaper.bitsOf (ch.coord v).2 := by
  unfold coordinateWord chart d r read
  rw [parse_correct]
  exact coordinate_correct _ _ (by intro j; simp [RSGPaper.bitsOf]) v

theorem vectorCode_lt {s : ℕ} (v : Fin s → ZMod 2) : vectorCode v < 2 ^ s :=
  EIGBinaryAddress.number_lt _ _

theorem vectorCode_injective (s : ℕ) : Function.Injective (@vectorCode s) := by
  intro v w h
  have value := EIGBinaryAddress.number_injective s h
  have inject : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by decide
  funext i
  exact inject _ _ (congrFun value i)

private theorem value_ofFn (s : ℕ) (bits : Fin s → Bool) : Word.value (List.ofFn bits) = EIGBinaryAddress.number s bits := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.ofFn_succ, Word.value_cons, EIGBinaryAddress.number, ih]

theorem code_correct (v : Fin n) :
    code data v.val = (vectorCode (ch.coord v).1, vectorCode (ch.coord v).2) := by
  have count : d data = ch.d := by simp [d, read, parse_correct]
  unfold code
  dsimp only
  rw [coordinates_correct, count]
  let left := RSGPaper.bitsOf (ch.coord v).1
  let right := RSGPaper.bitsOf (ch.coord v).2
  have width : left.length = ch.d := by simp [left, RSGPaper.bitsOf]
  have take : (left ++ right).take ch.d = left := by
    simpa only [width] using (show (left ++ right).take left.length = left by rw [List.take_left])
  have drop : (left ++ right).drop ch.d = right := by
    simpa only [width] using (show (left ++ right).drop left.length = right by rw [List.drop_left])
  change (Word.value ((left ++ right).take ch.d), Word.value ((left ++ right).drop ch.d)) = _
  rw [take, drop]
  simp only [left, right, RSGPaper.bitsOf, value_ofFn, vectorCode]

theorem adj_correct (u v : Fin n) : adj data u.val v.val = @decide (G.Adj u v) (isAdj u v) := by
  let rows (j : Fin n) := List.ofFn fun k : Fin n => @decide (G.Adj j k) (isAdj j k)
  have row := coordinate_correct rows n (by intro j; simp [rows]) u
  have atV := congrArg (fun words : RSGRecognition.Word => words[v.val]?.getD false) row
  simp only [coordinate, List.getElem?_take, v.isLt, if_true, List.getElem?_drop] at atV
  simpa [adj, entry, graph, order, read, parse_correct, rows, Nat.add_comm] using atV

theorem vectorCode_zero (s : ℕ) : vectorCode (0 : Fin s → ZMod 2) = 0 := by
  simpa [vectorCode] using EIGBinaryAddress.number_false s

theorem vectorCode_add {s : ℕ} (u v : Fin s → ZMod 2) :
    vectorCode (u + v) = (vectorCode u ^^^ vectorCode v) := by
  rw [vectorCode, vectorCode, vectorCode, ← EIGNumericBits.number_xor]
  apply congrArg (EIGBinaryAddress.number s)
  funext j
  have xor : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact xor _ _

theorem vectorCode_exists {s v : ℕ} (small : v < 2 ^ s) : ∃ x : Fin s → ZMod 2, vectorCode x = v := by
  let x (j : Fin s) : ZMod 2 := if EIGBinaryAddress.bitsOf s v j then 1 else 0
  refine ⟨x, ?_⟩
  have bits : (fun j => decide (x j = 1)) = EIGBinaryAddress.bitsOf s v := by
    funext j
    cases h : EIGBinaryAddress.bitsOf s v j <;> simp [x, h]
  rw [vectorCode, bits, EIGBinaryAddress.number_bitsOf _ _ small]

theorem vertex_correct (p : Pos ch.d) (a : Lab ch.r) :
    vertex data (vectorCode p) (vectorCode a) = (ch.coord.symm (p,a)).val := by
  let v := ch.coord.symm (p,a)
  let test (i : ℕ) := decide ((code data i).1 = vectorCode p) && decide ((code data i).2 = vectorCode a)
  have recognizes (u : Fin n) : test u.val = true ↔ u = v := by
    simp only [test, code_correct, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨pos, label⟩
      apply ch.coord.injective
      rw [show ch.coord v = (p,a) from ch.coord.apply_symm_apply _]
      exact Prod.ext (vectorCode_injective ch.d pos) (vectorCode_injective ch.r label)
    · rintro rfl
      simp [v]
  change (vertices data).findIdx test = v.val
  rw [vertices_correct]
  apply (List.findIdx_eq (by simpa using v.isLt)).mpr
  constructor
  · simpa only [List.getElem_range] using (recognizes v).mpr rfl
  · intro i hi
    simp only [List.getElem_range]
    have below := hi.trans v.isLt
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (Nat.ne_of_lt hi) (congrArg Fin.val ((recognizes ⟨i, below⟩).mp yes))

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false

namespace RSGPaper.MatrixBits

open EIGAmbientLabel
open EIGSiteChecks
open EIGLinearSystem
open EIGRawCoefficients (xorSum xorFold_bits)
open OAI.MetricKMedian.Binary.Automatic

theorem ofFn_map_range {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [← EIGNumericRuntime.finRange_vals, List.map_map, List.finRange, List.map_ofFn]
  rfl

theorem bit_pack {n : ℕ} (z : Bits n) (j : Fin n) : bit (pack z) j.val = toBool (z j) := by
  simp [bit, pack, j.isLt]

private theorem sum_ofFn {A : Type} [AddCommMonoid A] (n : ℕ) (g : Fin n → A) :
    (List.ofFn g).sum = ∑ i, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem columnFold_correct (cols : Word) (f : ℕ → Bool) (coef input : Bits cols.length)
    (reads : ∀ j : Fin cols.length, f j.val = toBool (coef j)) :
    columnFold cols f (pack input) = toBool (∑ j, coef j * input j) := by
  unfold columnFold xorSum
  rw [xorFold_bits, fromBool_false, zero_add, ofFn_map_range]
  congr 1
  rw [List.map_ofFn]
  simp only [Function.comp_def, bit_pack, reads, ← toBool_and, fromBool_toBool, sum_ofFn]

theorem apply_correct (rows cols : Word) (f : ℕ → ℕ → Bool) (M : Fin rows.length → Bits cols.length)
    (x : Bits cols.length) (reads : ∀ (i : Fin rows.length) (j : Fin cols.length), f i.val j.val = toBool (M i j)) :
    apply rows cols f (pack x) = pack (fun i => ∑ j, M i j * x j) := by
  rw [apply, ofFn_map_range, pack]
  congr 1
  funext i
  exact columnFold_correct cols (f i.val) (M i) x (reads i)

end RSGPaper.MatrixBits

end

section

set_option autoImplicit false

namespace RSGPaper.TransporterDual

open RSGRecognition
open ChartTransporters
open ChartNumericInput
open NumericTransporters
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic
open EIGAmbientLabel (Bit Bits)
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack basis apply_basis)

open QMCNumericRuntime (parser_take_poly)

theorem encoded_bit {s : ℕ} (a : Bits s) (j : Fin s) : (vectorCode a).testBit j.val = toBool (a j) :=
  number_testBit _ _ _

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

end Correct

end RSGPaper.TransporterDual

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLiftFamilies

open RSGRecognition
open ChartTransporters
open ChartActions

variable {V : Type} (ch : BinaryChart V)

theorem mem_support {D : Submodule (ZMod 2) (Profiles ch)} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (a : Pos ch.d) (f : Profiles ch) :
    perm ch a f ∈ support ch D lift laws ↔ f + lift a ∈ D := by
  constructor
  · rintro ⟨b,g,same,gg⟩
    obtain ⟨rfl, rfl⟩ := perm_inj ch same
    exact gg
  · exact fun h => ⟨a,f,rfl,h⟩

theorem pure_iff {D : Submodule (ZMod 2) (Profiles ch)} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (f : Profiles ch) :
    perm ch 0 f ∈ support ch D lift laws ↔ f ∈ D := by
  rw [mem_support, mem_add_fixed ch laws.zero]

theorem all_in_chart {D : Submodule (ZMod 2) (Profiles ch)} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) {g : Equiv.Perm V} (member : g ∈ support ch D lift laws) :
    InChart ch g := by
  obtain ⟨a,f,rfl,_⟩ := member
  exact (inChart_iff ch _).mpr ⟨a,f,rfl⟩

end RSGPaper.ChartLiftFamilies

end

section

set_option autoImplicit false

namespace RSGPaper.ChartWitnesses

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies

variable {V : Type} (ch : BinaryChart V) (G : SimpleGraph V)

theorem swap_valid {u v : V} (edge : G.Adj u v) (f : GraphAut G)
    (twice : f.val ^ 2 = 1) (forward : f.val u = v) (backward : f.val v = u) :
    ValidAt G (.inr ⟨s(u, v), edge⟩) f := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    change f.val * f.val = (1 : Equiv.Perm V)
    exact (pow_two f.val).symm.trans twice
  · intro ident
    have atU := congrArg (fun g : GraphAut G => g.val u) ident
    exact (G.ne_of_adj edge) (atU.symm.trans forward)
  · intro x y endpoints
    have equalities := (Sym2.eq_iff.mp endpoints)
    rcases equalities with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨forward, backward⟩
    · exact ⟨backward, forward⟩

theorem vertex_valid {x : V} (neighbor : ∃ y, G.Adj x y) (f : GraphAut G)
    (twice : f.val ^ 2 = 1) (fix : f.val x = x)
    (move : ∀ y, G.Adj x y → f.val y ≠ y) :
    ValidAt G (.inl x) f := by
  refine ⟨?_, ?_, fix, move⟩
  · apply Subtype.ext
    change f.val * f.val = (1 : Equiv.Perm V)
    exact (pow_two f.val).symm.trans twice
  intro ident
  obtain ⟨y, edge⟩ := neighbor
  exact move y edge (congrArg (fun g : GraphAut G => g.val y) ident)

theorem commute_on_edge (H : Subgroup (Equiv.Perm V)) {f h : Equiv.Perm V} {u v : V}
    (fmem : f ∈ H) (hmem : h ∈ H) (forward : f u = v) (backward : f v = u)
    (central : ∀ g ∈ H, g u = u → g v = v → f * g = g * f)
    (images : (h u = u ∧ h v = v) ∨ (h u = v ∧ h v = u)) :
    f * h = h * f := by
  rcases images with fixed | swapped
  · exact central h hmem fixed.1 fixed.2
  · have fixU : (f * h) u = u := by change f (h u) = u; rw [swapped.1, backward]
    have fixV : (f * h) v = v := by change f (h v) = v; rw [swapped.2, forward]
    have eq := central (f * h) (H.mul_mem fmem hmem) fixU fixV
    rw [mul_assoc f h f] at eq
    exact mul_left_cancel eq

theorem member_site_zero {H : Subgroup (Equiv.Perm V)} (charted : ∀ g ∈ H, InChart ch g)
    {g : Equiv.Perm V} (hg : g ∈ H) {x : V} (fix : g x = x) :
    ∃ f : Profiles ch, g = perm ch 0 f ∧ f (ch.coord x).1 = 0 := by
  obtain ⟨a,f,rfl⟩ := (inChart_iff ch g).mp (charted g hg)
  obtain ⟨h, b⟩ := (moves_iff ch a f x x).mp fix
  have z : a = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  exact ⟨f, congrArg (fun a => perm ch a f) z, b.trans (add_self _)⟩

theorem setwise_cases {u v : V} (edge : G.Adj u v) (g : GraphAut G)
    (holds : edgeImage G g ⟨s(u,v), edge⟩ = ⟨s(u,v), edge⟩) :
    (g.val u = u ∧ g.val v = v) ∨ (g.val u = v ∧ g.val v = u) := by
  have eq : s(g.val u, g.val v) = s(u, v) := congrArg Subtype.val holds
  exact Sym2.eq_iff.mp eq

end RSGPaper.ChartWitnesses

end

section

set_option autoImplicit false

namespace RSGPaper.ChartZeroLabels

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartWitnesses

variable {V : Type} (ch : BinaryChart V) (G : SimpleGraph V)

theorem labels_zero (empty : ch.r = 0) (f : Profile ch.d ch.r) : f = 0 := by
  funext x i
  exact (by simpa [empty] using i.isLt : False).elim

theorem direction_exchange (empty : ch.r = 0) (u v : V) :
    perm ch (direction ch u v) 0 u = v ∧ perm ch (direction ch u v) 0 v = u := by
  have lab (x y : V) : (ch.coord x).2 + (ch.coord y).2 = 0 := by
    funext i
    exact (by simpa [empty] using i.isLt : False).elim
  have p := ChartTransporters.add_self (ch.coord u).1
  have q := ChartTransporters.add_self (ch.coord v).1
  constructor
  · apply (moves_iff ch _ _ _ _).mpr
    refine ⟨?_, (lab u v).symm⟩
    unfold direction
    rw [← add_assoc, p, zero_add]
  · apply (moves_iff ch _ _ _ _).mpr
    refine ⟨?_, (lab v u).symm⟩
    unfold direction
    rw [add_comm (ch.coord u).1 (ch.coord v).1, ← add_assoc, q, zero_add]

theorem all_commute (empty : ch.r = 0) {g h : Equiv.Perm V}
    (cg : InChart ch g) (hg : InChart ch h) : g * h = h * g := by
  obtain ⟨a,f,rfl⟩ := (inChart_iff ch g).mp cg
  obtain ⟨b,z,rfl⟩ := (inChart_iff ch h).mp hg
  rw [labels_zero ch empty f, labels_zero ch empty z, comp, comp, add_comm a b]
  rfl

theorem edge_reduction [Finite V] (empty : ch.r = 0) :
    (∃ σ : IdxType G IndexKind.edge → GraphAut G, IsSystem G IndexKind.edge σ ∧
        ∀ a, InChart ch (σ a).val) ↔
      ∀ u v, G.Adj u v → perm ch (direction ch u v) 0 ∈ GraphAut G := by
  constructor
  · rintro ⟨σ, laws, permitted⟩ u v edge
    let e : G.edgeSet := ⟨s(u,v), edge⟩
    let f := σ e
    have forward : f.val u = v := (laws.1 e).2.2 u v rfl |>.1
    obtain ⟨a,p,eq⟩ := (inChart_iff ch f.val).mp (permitted e)
    have first : (ch.coord v).1 = (ch.coord u).1 + a :=
      ((moves_iff ch a p u v).mp (eq ▸ forward)).1
    have name : a = direction ch u v := by
      unfold direction
      rw [first, ← add_assoc, ChartTransporters.add_self, zero_add]
    rw [name, labels_zero ch empty p] at eq
    exact eq ▸ f.property
  · intro exchanges
    let H := ChartActions.allowed ch ⊓ GraphAut G
    have contained : H ≤ GraphAut G := inf_le_right
    have criterion : CentralWitnessCriterion G IndexKind.edge H := by
      intro e
      have shape : ∃ u v, e.val = s(u,v) := e.val.inductionOn fun u v => ⟨u,v,rfl⟩
      obtain ⟨u,v,h⟩ := shape
      have edge : G.Adj u v := by have p := e.property; rwa [h] at p
      have same : e = ⟨s(u,v), edge⟩ := Subtype.ext h
      let f : GraphAut G := ⟨_, exchanges u v edge⟩
      have mem : f.val ∈ H := ⟨⟨_,0,rfl⟩, f.property⟩
      have one : actK G IndexKind.edge 1 e = e := by
        apply Subtype.ext
        change Sym2.map (⇑((1 : GraphAut G).val)) e.val = e.val
        simp only [OneMemClass.coe_one, Equiv.Perm.coe_one, Sym2.map_id', id_eq]
      refine ⟨1, H.one_mem, f, mem, ?_, ?_⟩
      · have valid := direction_exchange ch empty u v
        rw [one, same]
        exact swap_valid G edge f
          ((involution_iff ch _ _).mpr (map_zero _)) valid.1 valid.2
      · intro h hm _
        apply Subtype.ext
        exact all_commute ch empty ((allowed_iff ch _).mp mem.1) ((allowed_iff ch _).mp hm.1)
    obtain ⟨σ, laws, supp⟩ := ((thm_3_2_supporting_subgroup_criterion G IndexKind.edge).1 H contained).mpr criterion
    exact ⟨σ, laws, fun e => (allowed_iff ch _).mp (supp.1 e).1⟩

end RSGPaper.ChartZeroLabels

end

section

set_option autoImplicit false

namespace RSGPaper.ChartZeroCheck

open RSGRecognition
open ChartTransporters
open ChartNumericInput
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

theorem all_vertices (test : Pair → Bool) :
    (vertexPairs data).all test = true ↔ ∀ u v : Fin n, test (u.val,v.val) = true := by
  rw [vertexPairs, vertices_correct, List.all_eq_true]
  constructor
  · intro law u v
    apply law
    exact List.mem_product.mpr ⟨List.mem_range.mpr u.isLt, List.mem_range.mpr v.isLt⟩
  · rintro law ⟨u,v⟩ inside
    have members : u ∈ List.range n ∧ v ∈ List.range n := List.mem_product.mp inside
    exact law ⟨u,List.mem_range.mp members.1⟩ ⟨v,List.mem_range.mp members.2⟩

theorem applyShift_correct (a : Pos ch.d) (v : Fin n) :
    applyShift data (vectorCode a) v.val = (perm ch a 0 v).val := by
  unfold applyShift
  rw [code_correct]
  dsimp only
  rw [← vectorCode_add, vertex_correct]
  congr 1
  apply ch.coord.injective
  simpa using (coords ch a (0 : Profile ch.d ch.r) v).symm

private theorem relation_same {P Q : Prop} [Decidable P] [Decidable Q] :
    (decide P == decide Q) = true ↔ (P ↔ Q) := by by_cases P <;> by_cases Q <;> simp_all

theorem automorphism_correct (a : Pos ch.d) :
    automorphism data (vectorCode a) = true ↔ perm ch a 0 ∈ GraphAut G := by
  rw [automorphism, all_vertices]
  have test (u v : Fin n) :
      preserved data (vectorCode a) (u.val,v.val) = true ↔
        (G.Adj (perm ch a 0 u) (perm ch a 0 v) ↔ G.Adj u v) := by
    simp only [preserved, applyShift_correct, adj_correct]
    exact (@relation_same _ _ (isAdj u v) (isAdj _ _)).trans Iff.comm
  exact forall₂_congr test

theorem direction_correct (u v : Fin n) :
    direction data u.val v.val = vectorCode (ChartZeroLabels.direction ch u v) := by
  rw [direction, code_correct, code_correct, ChartZeroLabels.direction, vectorCode_add]

theorem edgeCheck_correct (empty : ch.r = 0) :
    edgeCheck data = true ↔ ∃ σ : IdxType G .edge → GraphAut G, IsSystem G .edge σ ∧
      ∀ a, InChart ch (σ a).val := by
  rw [ChartZeroLabels.edge_reduction ch G empty, edgeCheck, all_vertices]
  have test (u v : Fin n) :
      suitable data (u.val,v.val) = true ↔ G.Adj u v → perm ch (ChartZeroLabels.direction ch u v) 0 ∈ GraphAut G := by
    simp only [suitable, adj_correct, direction_correct]
    by_cases edge : G.Adj u v
    · have raw : @decide (G.Adj u v) (isAdj u v) = true := @decide_eq_true _ (isAdj u v) edge
      rw [raw]
      simpa only [Bool.not_true, Bool.false_or, edge, true_implies] using
        automorphism_correct G isAdj ch (ChartZeroLabels.direction ch u v)
    · have raw : @decide (G.Adj u v) (isAdj u v) = false := @decide_eq_false _ (isAdj u v) edge
      simp [raw, edge]
  exact forall₂_congr test

end Correct

end RSGPaper.ChartZeroCheck

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLiftExtraction

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies

variable {V : Type} (ch : BinaryChart V)

def pureKernel (H : Subgroup (Equiv.Perm V)) : Submodule (ZMod 2) (Profiles ch) where
  carrier := {f | perm ch 0 f ∈ H}
  zero_mem' := by
    change perm ch 0 0 ∈ H
    rw [identity]
    exact H.one_mem
  add_mem' := by
    intro f g hf hg
    change perm ch 0 f ∈ H at hf
    change perm ch 0 g ∈ H at hg
    change perm ch 0 (f + g) ∈ H
    have both := H.mul_mem hg hf
    rw [comp, add_zero] at both
    have z : shiftProfile ch 0 g = g := by funext x; simp [shiftProfile]
    rwa [z] at both
  smul_mem' := by
    intro c f inside
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    change perm ch 0 f ∈ H at inside
    change perm ch 0 (c • f) ∈ H
    rcases bit c with rfl | rfl
    · rw [zero_smul, identity]; exact H.one_mem
    · simpa only [one_smul] using inside

end RSGPaper.ChartLiftExtraction

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTestSemantics

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartWitnesses

variable {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)

def VertexTests (D : Kernel ch) : Prop :=
  ∀ u : V, ∃ f ∈ D, f (ch.coord u).1 = 0 ∧
    ∀ v, G.Adj u v → f (ch.coord v).1 ≠ 0

theorem graphAct_one (a : Index G) : act G 1 a = a := by
  cases a with
  | inl v => rfl
  | inr e =>
    change Sum.inr (edgeImage G 1 e) = Sum.inr e
    congr 1
    obtain ⟨⟨u,v⟩, isEdge⟩ := e
    exact Subtype.ext rfl

theorem edgeImage_one (e : G.edgeSet) : edgeImage G 1 e = e :=
  Sum.inr.inj (graphAct_one G (.inr e))

theorem direction_maps (u v : V) :
    (ch.coord v).1 = (ch.coord u).1 + ChartZeroLabels.direction ch u v := by
  simp only [ChartZeroLabels.direction, ← add_assoc, add_self, zero_add]

theorem direction_symmetric (u v : V) :
    ChartZeroLabels.direction ch u v = ChartZeroLabels.direction ch v u :=
  add_comm _ _

theorem vertex_witness {D : Kernel ch} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (automorphisms : support ch D lift laws ≤ GraphAut G)
    (adjacent : ∀ u, ∃ v, G.Adj u v) (test : VertexTests G ch D) (u : V) :
    ∃ f : GraphAut G, f.val ∈ support ch D lift laws ∧ ValidAt G (.inl u) f ∧
      ∀ h : GraphAut G, h.val ∈ support ch D lift laws → h.val u = u → f * h = h * f := by
  obtain ⟨profile, inside, fixed, moves⟩ := test u
  let f : Equiv.Perm V := perm ch 0 profile
  have member : f ∈ support ch D lift laws := (pure_iff ch laws _).mpr inside
  let g : GraphAut G := ⟨f, automorphisms member⟩
  refine ⟨g, member, vertex_valid G (adjacent u) g ?_ ?_ ?_, ?_⟩
  · exact (involution_iff ch 0 profile).mpr (by ext p i; simp [delta, add_self])
  · exact (fixes_iff ch profile u).mpr fixed
  · intro v edge eq
    exact moves v edge ((fixes_iff ch profile v).mp eq)
  · intro h hmem fix
    obtain ⟨other, eq, _⟩ := member_site_zero ch (fun _ member => all_in_chart ch laws member) hmem fix
    apply Subtype.ext
    change f * h.val = h.val * f
    rw [eq]
    exact (centralizes_iff ch 0 profile other).mpr (by ext p i; simp [delta, add_self])

theorem edge_witness {D : Kernel ch} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (automorphisms : support ch D lift laws ≤ GraphAut G)
    (test : EdgeTests G ch D lift) {u v : V} (edge : G.Adj u v) :
    ∃ f : GraphAut G, f.val ∈ support ch D lift laws ∧ ValidAt G (.inr ⟨s(u, v), edge⟩) f ∧
      ∀ h : GraphAut G, h.val ∈ support ch D lift laws →
        edgeImage G h ⟨s(u,v), edge⟩ = ⟨s(u,v), edge⟩ → f * h = h * f := by
  let a := ChartZeroLabels.direction ch u v
  obtain ⟨profile, inside, square, forward, backward, central⟩ := test u v edge
  let f : Equiv.Perm V := perm ch a profile
  have member : f ∈ support ch D lift laws := (mem_support ch laws a profile).mpr inside
  let g : GraphAut G := ⟨f, automorphisms member⟩
  have swaps : f u = v := (moves_iff ch a profile u v).mpr ⟨direction_maps ch u v, forward⟩
  have reversed : (ch.coord u).1 = (ch.coord v).1 + a := by
    rw [show a = ChartZeroLabels.direction ch v u from direction_symmetric ch u v]
    exact direction_maps ch v u
  have undoes : f v = u := (moves_iff ch a profile v u).mpr ⟨reversed, backward⟩
  refine ⟨g, member, swap_valid G edge g ((involution_iff ch a profile).mpr square) swaps undoes, ?_⟩
  intro h hmem eq
  apply Subtype.ext
  refine commute_on_edge (support ch D lift laws) member hmem swaps undoes ?_ (setwise_cases G edge h eq)
  intro j jmem fixU fixV
  obtain ⟨jprofile, equation, atU⟩ := member_site_zero ch (fun _ member => all_in_chart ch laws member) jmem fixU
  have atV := (fixes_iff ch jprofile v).mp (equation ▸ fixV)
  have jin := (pure_iff ch laws jprofile).mp (equation ▸ jmem)
  rw [equation]
  exact (centralizes_iff ch a profile jprofile).mpr (central jprofile jin atU atV)

theorem edge_sound [Finite V] {D : Kernel ch} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (automorphisms : support ch D lift laws ≤ GraphAut G)
    (test : EdgeTests G ch D lift) :
    ∃ σ : IdxType G .edge → GraphAut G, IsSystem G .edge σ ∧ ∀ e, InChart ch (σ e).val := by
  have central : CentralWitnessCriterion G .edge (support ch D lift laws) := by
    intro e
    refine ⟨1, (support ch D lift laws).one_mem, ?_⟩
    change ∃ f : GraphAut G, f.val ∈ support ch D lift laws ∧
      ValidAt G (.inr (edgeImage G 1 e)) f ∧ _
    rw [edgeImage_one]
    obtain ⟨⟨u,v⟩, edge⟩ := e
    exact edge_witness G ch laws automorphisms test edge
  obtain ⟨σ, system, supported⟩ := ((thm_3_2_supporting_subgroup_criterion G .edge).1
    (support ch D lift laws) automorphisms).mpr central
  exact ⟨σ, system, fun e => all_in_chart ch laws (supported.1 e)⟩

theorem full_sound [Finite V] {D : Kernel ch} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (automorphisms : support ch D lift laws ≤ GraphAut G)
    (adjacent : ∀ u, ∃ v, G.Adj u v) (vertexTest : VertexTests G ch D) (edgeTest : EdgeTests G ch D lift) :
    ∃ σ : IdxType G .full → GraphAut G, IsSystem G .full σ ∧ ∀ e, InChart ch (σ e).val := by
  have central : CentralWitnessCriterion G .full (support ch D lift laws) := by
    intro a
    refine ⟨1, (support ch D lift laws).one_mem, ?_⟩
    change ∃ f : GraphAut G, f.val ∈ support ch D lift laws ∧ ValidAt G (act G 1 a) f ∧ _
    rw [graphAct_one]
    cases a with
    | inl u =>
      obtain ⟨f, member, valid, center⟩ := vertex_witness G ch laws automorphisms adjacent vertexTest u
      exact ⟨f, member, valid, fun h hmem eq => center h hmem (Sum.inl.inj eq)⟩
    | inr e =>
      obtain ⟨⟨u,v⟩, edge⟩ := e
      obtain ⟨f, member, valid, center⟩ := edge_witness G ch laws automorphisms edgeTest edge
      exact ⟨f, member, valid, fun h hmem eq => center h hmem (Sum.inr.inj eq)⟩
  obtain ⟨σ, system, supported⟩ := ((thm_3_2_supporting_subgroup_criterion G .full).1
    (support ch D lift laws) automorphisms).mpr central
  exact ⟨σ, system, fun e => all_in_chart ch laws (supported.1 e)⟩

end RSGPaper.ChartTestSemantics

end

section

set_option autoImplicit false

namespace RSGPaper.ChartModelSemantics

open ChartModelBits
open ChartFactors (Bit Space)
open EIGSiteChecks (toBool fromBool toBool_fromBool)
open EIGLinearSystem (pack toBool_add)
open TransporterDual (labelFuel)
open EIGNumericBits (getAddRows)

theorem matrixMap_entry (rows cols : ℕ) (f : ℕ → ℕ → Bool) (z : Space cols) (i : Fin rows) :
    matrixMap rows cols f z i = ∑ j : Fin cols, fromBool (f i.val j.val) * z j := by
  simp [matrixMap, smul_eq_mul]

theorem numeric_apply (rows cols : Bits) (f : ℕ → ℕ → Bool) (z : Space cols.length) :
    MatrixBits.apply rows cols f (pack z) = pack (matrixMap rows.length cols.length f z) := by
  rw [MatrixBits.apply_correct rows cols f (fun i j => fromBool (f i.val j.val)) z
    (fun i j => (toBool_fromBool _).symm)]
  congr 1
  funext i
  exact (matrixMap_entry rows.length cols.length f z i).symm

theorem packed_length {m : ℕ} (z : Space m) : (pack z).length = m := List.length_ofFn

theorem numeric_apply_cast {rows cols : ℕ} (r c : Bits)
    (hr : r.length = rows) (hc : c.length = cols) (f : ℕ → ℕ → Bool) (z : Space cols) :
    MatrixBits.apply r c f (pack z) = pack (matrixMap rows cols f z) := by
  subst rows cols
  exact numeric_apply r c f z

theorem addPacked {m : ℕ} (x y : Space m) :
    EIGLinearSolve.addRows (pack x) (pack y) = pack (x + y) := by
  apply List.ext_getElem
  · simp [EIGLinearSolve.addRows_length, packed_length]
  · intro i left right
    have fit : i < m := by simpa [packed_length] using right
    let j : Fin m := ⟨i,fit⟩
    have eq := getAddRows (pack x) (pack y) i
    simp only [List.getElem?_eq_getElem left, Option.getD_some] at eq
    have xread := MatrixBits.bit_pack x j
    have yread := MatrixBits.bit_pack y j
    change (pack x)[i]?.getD false = toBool (x j) at xread
    change (pack y)[i]?.getD false = toBool (y j) at yread
    rw [eq, xread, yread, ← toBool_add]
    simp only [pack, List.getElem_ofFn]
    rfl

theorem act_correct (q : Model) (j : ℕ) {m : ℕ} (z : Space m) :
    act q j (pack z) = pack (actMap q j m z) := by
  let r := (labelFuel q.1).length
  simp only [act]
  rw [numeric_apply_cast (labelFuel q.1) (pack z) (rfl : (labelFuel q.1).length = r) (packed_length z)]
  rw [numeric_apply_cast (pack z) (labelFuel q.1) (packed_length z) (rfl : (labelFuel q.1).length = r)]
  rw [addPacked]
  rfl

theorem root_correct (q : Model) {m : ℕ} (z : Space m) :
    rootRead q (pack z) = pack (rootMap q m z) := by
  exact numeric_apply_cast (labelFuel q.1) (pack z) rfl (packed_length z) (readBit q) z

theorem fold_correct (q : Model) (coeff : ℕ) {m : ℕ} (indices : List ℕ)
    (initial : Space m →ₗ[Bit] Space m) (z : Space m) :
    fold indices (q,coeff,pack (initial z)) = (q,coeff,pack (foldMap q coeff m indices initial z)) := by
  induction indices generalizing initial with
  | nil => rfl
  | cons j rest ih =>
    rw [fold, List.foldl_cons]
    change fold rest (advance ((q,coeff,pack (initial z)), j)) = _
    unfold foldMap
    simp only [List.foldl_cons]
    by_cases selected : coeff.testBit j = true
    · simp only [advance, selected, if_true, act_correct]
      exact ih ((actMap q j m).comp initial)
    · have notSelected : coeff.testBit j = false := Bool.eq_false_iff.mpr selected
      simp only [advance, notSelected, Bool.false_eq_true, if_false]
      exact ih initial

theorem profile_correct (q : Model) (p : ℕ) {m : ℕ} (z : Space m) :
    profileValue q p (pack z) = pack (profileMap q p m z) := by
  simp only [profileValue]
  rw [show fold (List.range (positionFuel q.1).length).reverse (q,coefficients q p,pack z) =
    (q,coefficients q p,pack (foldMap q (coefficients q p) m (List.range (positionFuel q.1).length).reverse LinearMap.id z))
    from fold_correct q _ _ LinearMap.id z]
  exact root_correct q _

end RSGPaper.ChartModelSemantics

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLayout

open EIGAmbientLabel (Bit Bits)
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack)

def atIndex (m i : ℕ) : Bits m →ₗ[Bit] Bit :=
  if h : i < m then LinearMap.proj ⟨i,h⟩ else 0

end RSGPaper.ChartLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.ChartPackedSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartLayout
open ChartModelSemantics
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack)
open OAI.MetricKMedian.Binary

def vectorEquiv (w : ℕ) : Space w ≃ Fin (2 ^ w) :=
  Equiv.ofBijective (fun x => ⟨vectorCode x, vectorCode_lt x⟩) (by
    constructor
    · intro x y eq
      exact vectorCode_injective _ (congrArg Fin.val eq)
    · intro i
      obtain ⟨x, hx⟩ := vectorCode_exists i.isLt
      exact ⟨x, Fin.ext hx⟩)

theorem pack_reindex {width dest : ℕ} (eq : width = dest) (x : Space width) :
    pack (reindex eq x) = pack x := by
  subst dest
  rfl

theorem pack_value {w : ℕ} (x : Space w) : Word.value (pack x) = vectorCode x := by
  exact (EIGRawPositions.number_ofFn w (fun i => toBool (x i))).symm

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "modelBits" => model data mask
local notation "sites" => (2 ^ ch.d)
local notation "rankWidth" => nkernel modelBits
local notation "N" => ChartLayout.length sites ch.r rankWidth n

theorem kernel_read (p : Pos ch.d) (z : Space rankWidth) :
    profileValue modelBits (vectorCode p) (pack z) = pack (kernel G isAdj ch mask z p) := by
  rw [profile_correct]
  exact (pack_reindex (number_labels G isAdj ch mask) _).symm

end Valid

end RSGPaper.ChartPackedSemantics

end

section

set_option autoImplicit false

namespace RSGPaper.ChartRoot

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartTestSemantics

variable {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)

def RootOnto (D : Kernel ch) : Prop := ∀ label : Lab ch.r, ∃ f ∈ D, f 0 = label

theorem onto_everywhere {D : Kernel ch} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (onto : RootOnto ch D) :
    ∀ p label, ∃ f ∈ D, f p = label := by
  intro p label
  obtain ⟨f, member, value⟩ := onto label
  refine ⟨shiftProfile ch p f, laws.invariant p f member, ?_⟩
  simpa only [shiftProfile, add_self] using value

theorem transitive {D : Kernel ch} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (onto : RootOnto ch D) :
    ∀ u v : V, ∃ g ∈ support ch D lift laws, g u = v := by
  intro u v
  let a := ChartZeroLabels.direction ch u v
  let p := (ch.coord u).1
  let label := (ch.coord u).2 + (ch.coord v).2
  obtain ⟨f, member, value⟩ := onto_everywhere ch laws onto p (label + lift a p)
  let g := f + lift a
  refine ⟨perm ch a g, (mem_support ch laws _ _).mpr ?_,
    (moves_iff ch a g u v).mpr ⟨direction_maps ch u v, ?_⟩⟩
  · simpa only [g, add_cancel_right] using member
  · change f p + lift a p = label
    rw [value, add_cancel_right]

theorem from_root {D : Kernel ch} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (automorphisms : support ch D lift laws ≤ GraphAut G)
    (onto : RootOnto ch D) (test : RootTest G ch D) : VertexTests G ch D := by
  obtain ⟨f, member, fixed, moves⟩ := test
  intro u
  obtain ⟨g, gmem, goes⟩ := transitive ch laws onto (root ch) u
  have gaut := automorphisms gmem
  obtain ⟨a, glabel, rfl⟩ := (inChart_iff ch g).mp (all_in_chart ch laws gmem)
  refine ⟨shiftProfile ch a f, laws.invariant a f member, ?_, ?_⟩
  · have p := ((moves_iff ch a glabel (root ch) u).mp goes).1
    rw [show (ch.coord u).1 = a by simpa [root] using p, shiftProfile, add_self]
    exact fixed
  · intro v edge
    have adj : G.Adj (root ch) ((perm ch a glabel)⁻¹ v) :=
      (gaut (root ch) ((perm ch a glabel)⁻¹ v)).mp (by simpa [goes] using edge)
    have p : (ch.coord ((perm ch a glabel)⁻¹ v)).1 = (ch.coord v).1 + a := by
      rw [inverse, coords]
    simpa only [shiftProfile, p] using moves _ adj

end RSGPaper.ChartRoot

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.ChartKernelSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartLiftExtraction
open ChartLinearLifts
open ChartPackedSemantics
open ChartLayout
open ChartTestSemantics
open ChartKernelChecks
open EIGSiteChecks (toBool fromBool toBool_fromBool fromBool_toBool toBool_injective toBool_zero)
open EIGLinearSystem (pack basis basis_sum toBool_add)
open ChartPackedEquations (kernelBit)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "K" => kernel G isAdj ch mask
local notation "decoded" => LinearMap.range (kernel G isAdj ch mask)

theorem bit_correct (p : Pos ch.d) (j : Fin ch.r) (z : Space rankWidth) :
    kernelBit q (vectorCode p) (pack z) j.val = toBool (K z p j) := by
  rw [kernelBit, kernel_read]
  exact MatrixBits.bit_pack _ j

theorem basis_correct (p : Pos ch.d) (c : Fin rankWidth) (j : Fin ch.r) :
    ChartKernelChecks.basisValue q (vectorCode p) c.val j.val = toBool (K (basis c) p j) := by
  unfold ChartKernelChecks.basisValue
  have unit := AffineSolver.unit_correct (kernelFuel q) c
  change kernelBit q (vectorCode p) (AffineSolver.unit (kernelFuel q) c.val) j.val = _
  rw [unit]
  exact bit_correct G isAdj ch mask p j (basis c)

def posOf (p : ℕ) : Pos ch.d :=
  (vectorEquiv ch.d).symm ⟨p % (2 ^ ch.d), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

@[simp] theorem posOf_code (p : Pos ch.d) : posOf ch (vectorCode p) = p := by
  unfold posOf
  calc
    _ = (vectorEquiv ch.d).symm (vectorEquiv ch.d p) := by
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt (vectorCode_lt p))
    _ = p := (vectorEquiv ch.d).symm_apply_apply p

def readLinear (p j : ℕ) : Space rankWidth →ₗ[Bit] Bit :=
  (atIndex ch.r j).comp ((LinearMap.proj (posOf ch p)).comp K)

theorem readLinear_code (p : Pos ch.d) (j : Fin ch.r) (z : Space rankWidth) :
    readLinear G isAdj ch mask (vectorCode p) j.val z = K z p j := by
  simp [readLinear, atIndex, j.isLt]

theorem points_list :
    positionBits q = (List.range (2 ^ ch.d)).product (List.range ch.r) := by
  simp only [positionBits, labelIndices, number_labels G isAdj ch mask]
  exact congrArg (fun xs : List ℕ => xs.product (List.range ch.r)) (positions_correct G isAdj ch)

theorem point_mem (p : Pos ch.d) (j : Fin ch.r) :
    (vectorCode p,j.val) ∈ positionBits q := by
  rw [points_list]
  exact List.mem_product.mpr ⟨List.mem_range.mpr (vectorCode_lt p), List.mem_range.mpr j.isLt⟩

theorem point_decode (x : ℕ × ℕ) (inside : x ∈ positionBits q) :
    ∃ (p : Pos ch.d) (j : Fin ch.r), x = (vectorCode p,j.val) := by
  rcases x with ⟨a,b⟩
  rw [points_list] at inside
  have bounds : a ∈ List.range (2 ^ ch.d) ∧ b ∈ List.range ch.r := List.mem_product.mp inside
  obtain ⟨p,h⟩ := vectorCode_exists (List.mem_range.mp bounds.1)
  exact ⟨p,⟨b,List.mem_range.mp bounds.2⟩,Prod.ext h.symm rfl⟩

theorem solveProfile (target : Profile ch.d ch.r) (f : ℕ × ℕ → List Bool → Bool)
    (evaluator : ∀ (p : Pos ch.d) (j : Fin ch.r) (z : Space rankWidth),
      f (vectorCode p,j.val) (pack z) = toBool (K z p j + target p j)) :
    AffineSolver.test (kernelFuel q) (positionBits q) f = true ↔ target ∈ decoded := by
  let rhs (key : ℕ × ℕ) := atIndex ch.r key.2 (target (posOf ch key.1))
  have evaluate (key : ℕ × ℕ) (member : key ∈ positionBits q) (z : Space rankWidth) :
      f key (pack z) = toBool (readLinear G isAdj ch mask key.1 key.2 z + rhs key) := by
    obtain ⟨p,j,rfl⟩ := point_decode G isAdj ch mask key member
    rw [evaluator, readLinear_code]
    simp [rhs, atIndex, j.isLt]
  rw [AffineSolver.test_correct _ _ (fun key => readLinear G isAdj ch mask key.1 key.2) rhs f evaluate]
  constructor
  · rintro ⟨z, agrees⟩
    refine ⟨z, ?_⟩
    funext p j
    have result := agrees (vectorCode p,j.val) (point_mem G isAdj ch mask p j)
    change readLinear G isAdj ch mask (vectorCode p) j.val z = rhs (vectorCode p,j.val) at result
    rw [readLinear_code G isAdj ch mask p j z] at result
    simpa [rhs, atIndex, j.isLt] using result
  · rintro ⟨z,rfl⟩
    refine ⟨z, fun key inside => ?_⟩
    obtain ⟨p,j,rfl⟩ := point_decode G isAdj ch mask key inside
    change readLinear G isAdj ch mask (vectorCode p) j.val z = rhs (vectorCode p,j.val)
    rw [readLinear_code G isAdj ch mask p j z]
    simp [rhs, atIndex, j.isLt]

theorem shift_test (a : Pos ch.d) (c : Fin rankWidth) :
    shiftMember q (vectorCode a,c.val) = true ↔ shiftProfile ch a (K (basis c)) ∈ decoded := by
  unfold shiftMember
  apply solveProfile
  intro p j z
  rw [shiftValue, ← vectorCode_add, bit_correct, basis_correct, ← toBool_add]
  rfl

theorem invariant_correct :
    ChartKernelChecks.invariant q = true ↔ ∀ a f, f ∈ decoded → shiftProfile ch a f ∈ decoded := by
  have all :
      ChartKernelChecks.invariant q = true ↔ ∀ (a : Pos ch.d) (c : Fin rankWidth),
        shiftProfile ch a (K (basis c)) ∈ decoded := by
    unfold ChartKernelChecks.invariant
    change ((positions data).product (kernelIndices q)).all (shiftMember q) = true ↔ _
    rw [positions_correct G isAdj ch, kernelIndices, List.all_eq_true]
    constructor
    · intro tests a c
      exact (shift_test G isAdj ch mask a c).mp
        (tests _ (List.mem_product.mpr ⟨List.mem_range.mpr (vectorCode_lt a), List.mem_range.mpr c.isLt⟩))
    · rintro tests ⟨a,c⟩ mem
      have codes : a ∈ List.range (2 ^ ch.d) ∧ c ∈ List.range rankWidth := List.mem_product.mp mem
      obtain ⟨p,rfl⟩ := vectorCode_exists (List.mem_range.mp codes.1)
      exact (shift_test G isAdj ch mask p ⟨c,List.mem_range.mp codes.2⟩).mpr (tests _ _)
  rw [all]
  constructor
  · rintro generators a _ ⟨z,rfl⟩
    let M := (LinearMap.funLeft Bit (Lab ch.r) (fun p : Pos ch.d => p + a)).comp K
    change M z ∈ decoded
    rw [← basis_sum z, map_sum]
    exact Submodule.sum_mem decoded fun c _ => by
      rw [map_smul]
      exact Submodule.smul_mem decoded (z c) (generators a c)
  · intro stable a c
    exact stable a _ ⟨basis c,rfl⟩

end Valid

end RSGPaper.ChartKernelSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.ChartKernelSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartLiftExtraction
open ChartLinearLifts
open ChartPackedSemantics
open ChartLayout
open ChartTestSemantics
open ChartKernelChecks
open EIGSiteChecks (toBool fromBool toBool_fromBool fromBool_toBool toBool_injective toBool_zero)
open EIGLinearSystem (pack basis basis_sum toBool_add)
open ChartPackedEquations (kernelBit)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "K" => kernel G isAdj ch mask
local notation "decoded" => LinearMap.range (kernel G isAdj ch mask)

theorem pureImage_correct (c : Fin rankWidth) (u : Fin n) :
    pureImage q c.val u.val = (perm ch 0 (K (basis c)) u).val := by
  unfold pureImage
  change vertex data (code data u.val).1
    ((code data u.val).2 ^^^ Word.value (profileValue q (code data u.val).1
      (AffineSolver.unit (kernelFuel q) c.val))) = _
  rw [code_correct G isAdj ch u]
  change vertex data (vectorCode (ch.coord u).1)
    (vectorCode (ch.coord u).2 ^^^ Word.value (profileValue q (vectorCode (ch.coord u).1)
      (AffineSolver.unit (kernelFuel q) c.val))) = _
  let z : Space rankWidth := basis c
  have unit : AffineSolver.unit (kernelFuel q) c.val = pack z :=
    AffineSolver.unit_correct (kernelFuel q) c
  have prof : profileValue q (vectorCode (ch.coord u).1) (AffineSolver.unit (kernelFuel q) c.val) =
      pack (K z (ch.coord u).1) :=
    (congrArg (profileValue q (vectorCode (ch.coord u).1)) unit).trans (kernel_read G isAdj ch mask (ch.coord u).1 z)
  have val := (congrArg Word.value prof).trans (pack_value (K z (ch.coord u).1))
  calc
    _ = vertex data (vectorCode (ch.coord u).1)
        (vectorCode (ch.coord u).2 ^^^ vectorCode (K z (ch.coord u).1)) :=
      congrArg (fun v => vertex data (vectorCode (ch.coord u).1) (vectorCode (ch.coord u).2 ^^^ v)) val
    _ = (perm ch 0 (K z) u).val := by
      rw [← vectorCode_add, vertex_correct G isAdj ch]
      apply congrArg Fin.val
      apply ch.coord.injective
      simp only [Equiv.apply_symm_apply, coords, add_zero]

private theorem adjacency_bool {P Q : Prop} [Decidable P] [Decidable Q] :
    (decide P == decide Q) = true ↔ (Q ↔ P) := by by_cases P <;> by_cases Q <;> simp_all

theorem pureGenerator_correct (c : Fin rankWidth) :
    pureGenerator q c.val = true ↔ perm ch 0 (K (basis c)) ∈ GraphAut G := by
  unfold pureGenerator
  change (ChartZeroCheck.vertexPairs data).all (purePreserves q c.val) = true ↔ _
  rw [ChartZeroCheck.all_vertices G isAdj ch]
  have test (u v : Fin n) :
      purePreserves q c.val (u.val,v.val) = true ↔
        (G.Adj (perm ch 0 (K (basis c)) u) (perm ch 0 (K (basis c)) v) ↔ G.Adj u v) := by
    unfold purePreserves
    change (adj data u.val v.val == adj data (pureImage q c.val u.val) (pureImage q c.val v.val)) = true ↔ _
    rw [pureImage_correct G isAdj ch mask c u, pureImage_correct G isAdj ch mask c v]
    rw [adj_correct G isAdj ch u v, adj_correct G isAdj ch]
    exact @adjacency_bool _ _ (isAdj u v) (isAdj _ _)
  exact forall₂_congr test

theorem pure_correct :
    ChartKernelChecks.pure q = true ↔ ∀ f ∈ decoded, perm ch 0 f ∈ GraphAut G := by
  have pass : ChartKernelChecks.pure q = true ↔ ∀ c : Fin rankWidth, perm ch 0 (K (basis c)) ∈ GraphAut G := by
    rw [ChartKernelChecks.pure, kernelIndices, List.all_eq_true]
    constructor
    · intro tests c
      exact (pureGenerator_correct G isAdj ch mask c).mp (tests _ (List.mem_range.mpr c.isLt))
    · intro tests c mem
      exact (pureGenerator_correct G isAdj ch mask ⟨c,List.mem_range.mp mem⟩).mpr (tests _)
  rw [pass]
  constructor
  · intro accepted _ inside
    obtain ⟨z,rfl⟩ := inside
    let P := pureKernel ch (GraphAut G)
    change K z ∈ P
    rw [← basis_sum z, map_sum]
    exact Submodule.sum_mem P fun c _ => by
      rw [map_smul]
      exact P.smul_mem (z c) (accepted c)
  · intro all c
    exact all _ ⟨basis c,rfl⟩

theorem reachable_correct (u : Lab ch.r) :
    reachable q (vectorCode u) = true ↔ ∃ z : Space rankWidth, K z 0 = u := by
  let value (j : ℕ) := readLinear G isAdj ch mask (vectorCode (0 : Pos ch.d)) j
  let rhs (j : ℕ) := atIndex ch.r j u
  have indices : labelIndices q = List.range ch.r := by rw [labelIndices, number_labels]
  have evaluate (j : ℕ) (inside : j ∈ labelIndices q) (z : Space rankWidth) :
      rootValue q (vectorCode u) j (pack z) = toBool (value j z + rhs j) := by
    rw [indices] at inside
    let i : Fin ch.r := ⟨j, List.mem_range.mp inside⟩
    change rootValue q (vectorCode u) i.val (pack z) = toBool (value i.val z + rhs i.val)
    have fromK := bit_correct G isAdj ch mask (0 : Pos ch.d) i z
    rw [vectorCode_zero] at fromK
    rw [rootValue, fromK, TransporterDual.encoded_bit, ← toBool_add]
    simp [value, rhs, readLinear_code, atIndex, i.isLt]
  rw [reachable, AffineSolver.test_correct _ _ value rhs _ evaluate]
  constructor
  · rintro ⟨z, solves⟩
    refine ⟨z, ?_⟩
    funext j
    have inside : j.val ∈ labelIndices q := by rw [indices]; exact List.mem_range.mpr j.isLt
    have result := solves j.val inside
    change readLinear G isAdj ch mask (vectorCode (0 : Pos ch.d)) j.val z = rhs j.val at result
    rw [readLinear_code G isAdj ch mask (0 : Pos ch.d) j z] at result
    simpa [rhs, atIndex, j.isLt] using result
  · rintro ⟨z, solves⟩
    refine ⟨z, fun j inside => ?_⟩
    rw [indices] at inside
    let i : Fin ch.r := ⟨j,List.mem_range.mp inside⟩
    change value i.val z = rhs i.val
    simpa [value, rhs, readLinear_code, atIndex, i.isLt] using congrFun solves i

theorem onto_correct :
    ChartKernelChecks.onto q = true ↔ ChartRoot.RootOnto ch decoded := by
  unfold ChartKernelChecks.onto
  change (labels data).all (reachable q) = true ↔ _
  rw [labels_correct G isAdj ch, List.all_eq_true]
  constructor
  · intro all u
    obtain ⟨z,agree⟩ := (reachable_correct G isAdj ch mask u).mp
      (all _ (List.mem_range.mpr (vectorCode_lt u)))
    exact ⟨K z, ⟨z,rfl⟩, agree⟩
  · rintro all j inside
    obtain ⟨u,rfl⟩ := vectorCode_exists (List.mem_range.mp inside)
    obtain ⟨f,⟨z,rfl⟩,eq⟩ := all u
    exact (reachable_correct G isAdj ch mask u).mpr ⟨z,eq⟩

end Valid

end RSGPaper.ChartKernelSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.ChartCenterSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartKernelSemantics
open ChartKernelChecks
open EIGSiteChecks (toBool toBool_one)
open EIGLinearSystem (pack toBool_add)
open ChartPackedEquations (kernelBit)
open OAI.MetricKMedian.Binary

theorem negated_bit (b : Bit) : (!toBool b) = toBool (b + 1) := by
  revert b
  decide

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "K" => kernel G isAdj ch mask
local notation "decoded" => LinearMap.range (kernel G isAdj ch mask)

theorem labelIndices_correct : labelIndices q = List.range ch.r := by
  rw [labelIndices, number_labels]

theorem center_mem (i j : ℕ) :
    (i,j) ∈ centerEquations q ↔ (i,j) = (2,0) ∨ ((i = 0 ∨ i = 1) ∧ j < ch.r) := by
  rw [centerEquations, labelIndices_correct, List.mem_append, List.mem_singleton]
  have pair : (i,j) ∈ ([0,1] : List ℕ).product (List.range ch.r) ↔
      i ∈ ([0,1] : List ℕ) ∧ j ∈ List.range ch.r := List.mem_product
  rw [pair, List.mem_range]
  simp

def centerMap (u v : Fin n) (p : Pos ch.d) (j : Fin ch.r) (key : ℕ × ℕ) : Space rankWidth →ₗ[Bit] Bit :=
  if key.1 = 0 then readLinear G isAdj ch mask (vectorCode (ch.coord u).1) key.2
  else if key.1 = 1 then readLinear G isAdj ch mask (vectorCode (ch.coord v).1) key.2
  else
    readLinear G isAdj ch mask (vectorCode p) j.val +
    readLinear G isAdj ch mask (vectorCode (p + ChartZeroLabels.direction ch u v)) j.val

def centerTarget (key : ℕ × ℕ) : Bit :=
  if key.1 = 0 ∨ key.1 = 1 then 0 else 1

theorem center_bit (u v : Fin n) (p : Pos ch.d) (j : Fin ch.r)
    (key : ℕ × ℕ) (inside : key ∈ centerEquations q) (z : Space rankWidth) :
    centerValue (q,(u.val,v.val),(vectorCode p,j.val)) key (pack z) =
      toBool (centerMap G isAdj ch mask u v p j key z + centerTarget key) := by
  rcases key with ⟨i,k⟩
  unfold centerValue
  dsimp only
  rw [show q.1 = data from rfl]
  rcases (center_mem G isAdj ch mask i k).mp inside with type | ⟨tag,index⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj type
    simp only [centerMap, centerTarget, Nat.reduceEqDiff, false_or, if_false,
      ChartZeroCheck.direction_correct G isAdj ch, ← vectorCode_add, bit_correct, readLinear_code, LinearMap.add_apply, ← toBool_add]
    exact negated_bit _
  · let j' : Fin ch.r := ⟨k,index⟩
    have fst := bit_correct G isAdj ch mask (ch.coord u).1 j' z
    have snd := bit_correct G isAdj ch mask (ch.coord v).1 j' z
    rcases tag with rfl | rfl
    · simp only [code_correct G isAdj ch, centerMap, centerTarget, true_or, if_true, add_zero]
      rw [show k = j'.val from rfl, fst, readLinear_code]
    · simp only [code_correct G isAdj ch, centerMap, centerTarget, Nat.reduceEqDiff, false_or, if_false, if_true, add_zero]
      rw [show k = j'.val from rfl, snd, readLinear_code]

theorem read_center_left (u v : Fin n) (p : Pos ch.d) (j i : Fin ch.r) (z : Space rankWidth) :
    centerMap G isAdj ch mask u v p j (0,i.val) z = K z (ch.coord u).1 i := by
  change readLinear G isAdj ch mask (vectorCode (ch.coord u).1) i.val z = _
  exact readLinear_code G isAdj ch mask (ch.coord u).1 i z

theorem read_center_right (u v : Fin n) (p : Pos ch.d) (j i : Fin ch.r) (z : Space rankWidth) :
    centerMap G isAdj ch mask u v p j (1,i.val) z = K z (ch.coord v).1 i := by
  change readLinear G isAdj ch mask (vectorCode (ch.coord v).1) i.val z = _
  exact readLinear_code G isAdj ch mask (ch.coord v).1 i z

theorem read_center_delta (u v : Fin n) (p : Pos ch.d) (j : Fin ch.r) (z : Space rankWidth) :
    centerMap G isAdj ch mask u v p j (2,0) z = delta (ChartZeroLabels.direction ch u v) (K z) p j := by
  change readLinear G isAdj ch mask (vectorCode p) j.val z +
    readLinear G isAdj ch mask (vectorCode (p + ChartZeroLabels.direction ch u v)) j.val z = _
  rw [readLinear_code G isAdj ch mask p j z,
    readLinear_code G isAdj ch mask (p + ChartZeroLabels.direction ch u v) j z]
  rfl

theorem centerFailure_correct (u v : Fin n) (p : Pos ch.d) (j : Fin ch.r) :
    centerFailure (q,(u.val,v.val),(vectorCode p,j.val)) = true ↔
      ∃ z : Space rankWidth, K z (ch.coord u).1 = 0 ∧ K z (ch.coord v).1 = 0 ∧
        delta (ChartZeroLabels.direction ch u v) (K z) p j = 1 := by
  have solve : AffineSolver.test (kernelFuel q) (centerEquations q)
      (centerValue (q,(u.val,v.val),(vectorCode p,j.val))) = true ↔
      ∃ z : Space rankWidth, ∀ e ∈ centerEquations q,
        centerMap G isAdj ch mask u v p j e z = centerTarget e :=
    AffineSolver.test_correct _ _ _ _ _ (center_bit G isAdj ch mask u v p j)
  rw [centerFailure, solve]
  constructor
  · rintro ⟨z, satisfies⟩
    refine ⟨z, ?_, ?_, ?_⟩
    · funext i
      have mem := (center_mem G isAdj ch mask 0 i.val).mpr (Or.inr ⟨Or.inl rfl,i.isLt⟩)
      exact (read_center_left G isAdj ch mask u v p j i z).symm.trans (satisfies (0,i.val) mem)
    · funext i
      have mem := (center_mem G isAdj ch mask 1 i.val).mpr (Or.inr ⟨Or.inr rfl,i.isLt⟩)
      exact (read_center_right G isAdj ch mask u v p j i z).symm.trans (satisfies (1,i.val) mem)
    · have mem := (center_mem G isAdj ch mask 2 0).mpr (Or.inl rfl)
      exact (read_center_delta G isAdj ch mask u v p j z).symm.trans (satisfies (2,0) mem)
  · rintro ⟨z, left, right, changes⟩
    refine ⟨z, ?_⟩
    rintro ⟨i,k⟩ mem
    rcases (center_mem G isAdj ch mask i k).mp mem with id | ⟨tag,index⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
      exact (read_center_delta G isAdj ch mask u v p j z).trans changes
    · let j' : Fin ch.r := ⟨k,index⟩
      rcases tag with rfl | rfl
      · change centerMap G isAdj ch mask u v p j (0,j'.val) z = 0
        exact (read_center_left G isAdj ch mask u v p j j' z).trans (congrFun left j')
      · change centerMap G isAdj ch mask u v p j (1,j'.val) z = 0
        exact (read_center_right G isAdj ch mask u v p j j' z).trans (congrFun right j')

theorem centers_correct :
    ChartKernelChecks.centers q = true ↔ EdgeCenters G ch decoded := by
  unfold ChartKernelChecks.centers
  change (ChartZeroCheck.vertexPairs data).all (centerAt q) = true ↔ _
  rw [ChartZeroCheck.all_vertices G isAdj ch]
  have no_failure (u v : Fin n) (edge : G.Adj u v) :
      centerAt q (u.val,v.val) = true ↔
      ∀ p : Pos ch.d, ∀ j : Fin ch.r, ¬ ∃ z : Space rankWidth,
        K z (ch.coord u).1 = 0 ∧ K z (ch.coord v).1 = 0 ∧
          delta (ChartZeroLabels.direction ch u v) (K z) p j = 1 := by
    have yes : adj data u.val v.val = true := (adj_correct G isAdj ch u v).trans
      (@decide_eq_true _ (isAdj u v) edge)
    rw [centerAt, show q.1 = data from rfl]
    simp only [yes, Bool.not_true, Bool.false_or, List.all_eq_true]
    constructor
    · intro all p j fails
      have check := all _ (point_mem G isAdj ch mask p j)
      have yes := (centerFailure_correct G isAdj ch mask u v p j).mpr fails
      simp [yes] at check
    · intro all key inside
      obtain ⟨p,j,rfl⟩ := point_decode G isAdj ch mask key inside
      have absent := all p j
      have value : centerFailure (q,(u.val,v.val),(vectorCode p,j.val)) = false :=
        Bool.eq_false_iff.mpr fun h => absent ((centerFailure_correct G isAdj ch mask u v p j).mp h)
      simp [value]
  constructor
  · intro all u v edge f member fixedU fixedV
    obtain ⟨z,rfl⟩ := member
    have safe := (no_failure u v edge).mp (all u v)
    funext p j
    have neq : delta (ChartZeroLabels.direction ch u v) (K z) p j ≠ 1 :=
      fun yes => safe p j ⟨z,fixedU,fixedV,yes⟩
    have bit : ∀ b : Bit, b ≠ 1 → b = 0 := by decide
    exact bit _ neq
  · intro center u v
    by_cases edge : G.Adj u v
    · apply (no_failure u v edge).mpr
      rintro p j ⟨z,first,second,one⟩
      have zero := center u v edge (K z) ⟨z,rfl⟩ first second
      have atBit := congrFun (congrFun zero p) j
      have falsehood : (1 : Bit) = 0 := one.symm.trans atBit
      exact (by decide : (1 : Bit) ≠ 0) falsehood
    · have no : adj data u.val v.val = false := (adj_correct G isAdj ch u v).trans
        (@decide_eq_false _ (isAdj u v) edge)
      rw [centerAt, show q.1 = data from rfl]
      simp only [no, Bool.not_false, Bool.true_or]

end Valid

end RSGPaper.ChartCenterSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.ChartRootSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartPackedSemantics
open ChartKernelChecks
open ChartRoot
open EIGLinearSystem (pack pack_exists)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "K" => kernel G isAdj ch mask

theorem root_index : vertex data 0 0 = (ChartRoot.root ch).val := by
  have h := vertex_correct G isAdj ch (0 : Pos ch.d) (0 : Lab ch.r)
  simpa only [vectorCode_zero, ChartRoot.root] using h

theorem packed_witness : ∃ z : Space rankWidth, witnessVector q = pack z := by
  have length : (witnessVector q).length = rankWidth := by simp [witnessVector, nkernel]
  obtain ⟨z,h⟩ := pack_exists (witnessVector q) length
  exact ⟨z,h.symm⟩

theorem vector_zero {k : ℕ} (x : Space k) : vectorCode x = 0 ↔ x = 0 := by
  rw [← vectorCode_zero k, (vectorCode_injective k).eq_iff]

theorem rootNeighbor_correct (z : Space rankWidth) (packs : witnessVector q = pack z) (u : Fin n) :
    rootNeighbor q (vertex data 0 0) u.val = true ↔
      G.Adj (root ch) u → K z (ch.coord u).1 ≠ 0 := by
  have word : profileValue q (vectorCode (ch.coord u).1) (witnessVector q) = pack (K z (ch.coord u).1) :=
    (congrArg (profileValue q (vectorCode (ch.coord u).1)) packs).trans (kernel_read G isAdj ch mask (ch.coord u).1 z)
  have decoded : (code data u.val).1 = vectorCode (ch.coord u).1 :=
    congrArg Prod.fst (code_correct G isAdj ch u)
  unfold rootNeighbor
  rw [show q.1 = data from rfl, root_index G isAdj ch, adj_correct G isAdj ch (root ch) u,
    decoded, word, pack_value]
  have nonzero : 0 < vectorCode (K z (ch.coord u).1) ↔ K z (ch.coord u).1 ≠ 0 := by
    rw [Nat.pos_iff_ne_zero, ne_eq, vector_zero]
  by_cases edge : G.Adj (root ch) u
  · have test : @decide _ (isAdj (root ch) u) = true := @decide_eq_true _ (isAdj _ _) edge
    rw [test]
    simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq, edge, true_implies] using nonzero
  · have test : @decide _ (isAdj (root ch) u) = false := @decide_eq_false _ (isAdj _ _) edge
    simp [test, edge]

theorem rootWitness_correct (z : Space rankWidth) (packs : witnessVector q = pack z) :
    rootWitness q = true ↔ K z 0 = 0 ∧ ∀ u, G.Adj (root ch) u → K z (ch.coord u).1 ≠ 0 := by
  have atRoot : Word.value (profileValue q 0 (witnessVector q)) = vectorCode (K z 0) := by
    have h := kernel_read G isAdj ch mask (0 : Pos ch.d) z
    rw [vectorCode_zero] at h
    exact (congrArg Word.value ((congrArg (profileValue q 0) packs).trans h)).trans (pack_value (K z 0))
  unfold rootWitness
  dsimp only
  rw [show q.1 = data from rfl, Bool.and_eq_true, atRoot, decide_eq_true_eq, vector_zero,
    vertices_correct G isAdj ch, List.all_eq_true]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro all u
    exact (rootNeighbor_correct G isAdj ch mask z packs u).mp (all _ (List.mem_range.mpr u.isLt))
  · intro all u member
    exact (rootNeighbor_correct G isAdj ch mask z packs ⟨u,List.mem_range.mp member⟩).mpr (all _)

theorem rootWitness_sound (h : rootWitness q = true) : RootTest G ch (LinearMap.range K) := by
  obtain ⟨z,packs⟩ := packed_witness G isAdj ch mask
  obtain ⟨fixed,moved⟩ := (rootWitness_correct G isAdj ch mask z packs).mp h
  exact ⟨K z,⟨z,rfl⟩,fixed,moved⟩

end Valid

end RSGPaper.ChartRootSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.ChartCheckerCorrect

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartActions
open ChartTransporters
open ChartLiftFamilies
open ChartLiftExtraction
open ChartRoot
open ChartTestSemantics
open ChartLinearLifts
open ChartCompleteness
open ChartPackedSemantics
open ChartKernelSemantics
open ChartCenterSemantics
open ChartRootSemantics
open ChartLiftSolverSemantics
open ChartKernelChecks

theorem neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (conn : G.Connected) (large : 2 ≤ n) :
    ∀ u, ∃ v, G.Adj u v := by
  haveI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro eq; exact Nat.zero_ne_one (congrArg Fin.val eq)⟩⟩
  exact conn.preconnected.exists_adj_of_nontrivial

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))
variable (full : Bool)

local notation "word" => chartInstanceWord G isAdj ch
local notation "data" => ChartNumericInput.read word
local notation "system" => HasChartSystem G ch (kind full)

theorem r_read : r data = ch.r := by simp [r, ChartNumericInput.read, ChartParser.parse_correct]

theorem sound (conn : G.Connected) (large : 2 ≤ n) (mask : ℕ)
    (accepted : ChartKernelChecks.test full data mask = true) : system := by
  by_cases empty : ch.r = 0
  · have raw : r data = 0 := (r_read G isAdj ch).trans empty
    simp only [ChartKernelChecks.test, raw, if_true, Bool.and_eq_true] at accepted
    have edge := (ChartZeroCheck.edgeCheck_correct G isAdj ch empty).mp accepted.2
    cases full with
    | false => exact edge
    | true => simp at accepted
  · let modelBits := model data mask
    have raw : r data ≠ 0 := fun h => empty ((r_read G isAdj ch).symm.trans h)
    unfold ChartKernelChecks.test at accepted
    rw [if_neg raw] at accepted
    change (decide (modelBits.2.2 ≤ maxDim data) && invariant modelBits &&
      ChartKernelChecks.pure modelBits && onto modelBits && centers modelBits &&
      ChartPackedEquations.liftsExist modelBits && (!full || rootWitness modelBits)) = true at accepted
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨⟨⟨⟨⟨⟨_,stable⟩,preserves⟩,rootOnto⟩,stableEdges⟩,solved⟩,guard⟩ := accepted
    obtain ⟨lift,laws,aut,edges⟩ := (lifts_correct G isAdj ch mask
      ((invariant_correct G isAdj ch mask).mp stable)
      ((pure_correct G isAdj ch mask).mp preserves)
      ((centers_correct G isAdj ch mask).mp stableEdges)).mp solved
    cases full with
    | false => exact edge_sound G ch laws aut edges
    | true =>
      have witness : rootWitness modelBits = true := by simpa using guard
      have test := rootWitness_sound G isAdj ch mask witness
      have onto := (onto_correct G isAdj ch mask).mp rootOnto
      exact full_sound G ch laws aut (neighbors G conn large)
        (from_root G ch laws aut onto test) edges

end Valid

end RSGPaper.ChartCheckerCorrect

end

open RSGRecognition in
theorem solution (full : Bool) (n : ℕ) (G : SimpleGraph (Fin n))
    (adj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (connected : G.Connected) (large : 2 ≤ n) (mask : ℕ)
    (accepted : RSGPaper.ChartKernelChecks.test full
      (RSGPaper.ChartNumericInput.read (RSGPaper.chartInstanceWord G adj ch)) mask = true) :
    RSGPaper.ChartCheckerCorrect.HasChartSystem G ch (RSGPaper.ChartCheckerCorrect.kind full) :=
  RSGPaper.ChartCheckerCorrect.sound G adj ch full connected large mask accepted
