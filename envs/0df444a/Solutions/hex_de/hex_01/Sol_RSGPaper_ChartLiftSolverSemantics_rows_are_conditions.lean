-- Prove2me | solution 1 for RSGPaper.ChartLiftSolverSemantics.rows_are_conditions
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T06:54:15.922496+00:00
-- url     : https://prove2.me/submissions/9ca3b1e3-a656-4d55-bb2f-b6621475e664

import Definitions.hex_9f.hex_fc.Def_rsg_paper_chart_lift_rows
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Equiv.Fin.Basic

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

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

def pack {n : ℕ} (a : Bits n) : Word := List.ofFn fun i => toBool (a i)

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

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGNumericBits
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

theorem relation_correct (p q : Pos ch.d) (u v : Lab ch.r) :
    relation data (vectorCode p) (vectorCode q) (vectorCode u) (vectorCode v) =
      @decide (adjacentAt G ch p q (u,v)) (isAdj _ _) := by
  rw [relation, vertex_correct, vertex_correct]
  exact adj_correct G isAdj ch _ _

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.NumericTransporters

open RSGRecognition
open ChartNumericInput
open ChartTransporters
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

theorem offsets_list : offsets data = (List.range (2 ^ ch.r)).product (List.range (2 ^ ch.r)) := by
  simp [offsets, labels_correct]

theorem pair_encoded (o : Offset) (inside : o ∈ offsets data) :
    ∃ u v : Lab ch.r, o = (vectorCode u, vectorCode v) := by
  rcases o with ⟨x,y⟩
  have range : (x,y) ∈ (List.range (2 ^ ch.r)) ×ˢ (List.range (2 ^ ch.r)) := by
    rw [offsets_list] at inside
    exact inside
  obtain ⟨first, second⟩ := List.mem_product.mp range
  obtain ⟨u, uEq⟩ := vectorCode_exists (List.mem_range.mp first)
  obtain ⟨v, vEq⟩ := vectorCode_exists (List.mem_range.mp second)
  exact ⟨u,v,Prod.ext uEq.symm vEq.symm⟩

theorem encoded_mem (u v : Lab ch.r) : (vectorCode u, vectorCode v) ∈ offsets data := by
  rw [offsets_list]
  exact List.mem_product.mpr ⟨List.mem_range.mpr (vectorCode_lt _), List.mem_range.mpr (vectorCode_lt _)⟩

theorem all_offsets (test : Offset → Bool) :
    (offsets data).all test = true ↔ ∀ u v : Lab ch.r, test (vectorCode u, vectorCode v) = true := by
  rw [List.all_eq_true]
  refine ⟨fun law u v => law _ (encoded_mem G isAdj ch u v), ?_⟩
  intro law o member
  obtain ⟨u,v,rfl⟩ := pair_encoded G isAdj ch o member
  exact law u v

private theorem decide_equality {a b : Prop} [Decidable a] [Decidable b] :
    (decide a == decide b) = true ↔ (a ↔ b) := by
  by_cases a <;> by_cases b <;> simp_all

theorem between_correct (a p q : Pos ch.d) (u v : Lab ch.r) :
    between (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v) = true ↔
      Between (adjacentAt G ch p q) (adjacentAt G ch (p+a) (q+a)) (u,v) := by
  unfold between Between
  rw [all_offsets]
  have displayed (x y : Lab ch.r) :
      compares (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v)
        (vectorCode x, vectorCode y) = true ↔
        (adjacentAt G ch p q (x,y) ↔ adjacentAt G ch (p+a) (q+a) (x+u,y+v)) := by
    simp only [compares, ← vectorCode_add, relation_correct]
    exact @decide_equality _ _ (isAdj _ _) (isAdj _ _)
  constructor
  · rintro law ⟨x,y⟩
    exact (displayed x y).mp (law x y)
  · intro law x y
    exact (displayed x y).mpr (law (x,y))

theorem stabilizes_correct (a p q : Pos ch.d) (u v : Lab ch.r) :
    stabilizes (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v) = true ↔
      (u,v) ∈ stabilizer (adjacentAt G ch (p+a) (q+a)) := by
  rw [stabilizes, ← vectorCode_add, ← vectorCode_add, ← vectorCode_zero ch.d, between_correct]
  simp only [add_zero]
  rfl

end Correct

end RSGPaper.NumericTransporters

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

theorem dot_correct {s : ℕ} (fuel : Word) (width : fuel.length = s) (a b : Bits s) :
    dot fuel (vectorCode a) (vectorCode b) = toBool (∑ i, a i * b i) := by
  subst s
  have encoded : lowBits fuel (vectorCode b) = pack b := by
    rw [lowBits, MatrixBits.ofFn_map_range, pack]
    congr 1
    funext j
    exact encoded_bit b j
  rw [dot, encoded]
  exact MatrixBits.columnFold_correct fuel _ a b (encoded_bit a)

theorem form_apply {s : ℕ} (a b u v : Bits s) :
    form a b (u,v) = (∑ i, a i * u i) + (∑ i, b i * v i) := by
  simp [form, rowForm, LinearMap.sum_apply, smul_eq_mul]

theorem form_surjective (s : ℕ) (f : Bits s × Bits s →ₗ[Bit] Bit) : ∃ a b, form a b = f := by
  let left := f.comp (LinearMap.inl Bit (Bits s) (Bits s))
  let right := f.comp (LinearMap.inr Bit (Bits s) (Bits s))
  refine ⟨fun i => left (basis i), fun i => right (basis i), ?_⟩
  apply DFunLike.ext
  rintro ⟨x,y⟩
  rw [form_apply, ← apply_basis left x, ← apply_basis right y]
  change f (x,0) + f (0,y) = f (x,y)
  rw [← map_add]
  congr 1
  simp

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

theorem evaluates (a b u v : Lab ch.r) :
    evaluate data (vectorCode a, vectorCode b) (vectorCode u, vectorCode v) = toBool (form a b (u,v)) := by
  rw [evaluate, form_apply, EIGLinearSystem.toBool_add]
  rw [dot_correct _ (labelFuel_width G isAdj ch), dot_correct _ (labelFuel_width G isAdj ch)]

theorem dual_correct (a p q : Pos ch.d) (u v : Lab ch.r) :
    dual (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v) = true ↔
    form u v ∈ (stabilizer (adjacentAt G ch (p+a) (q+a))).dualAnnihilator := by
  rw [dual, all_offsets G isAdj ch, Submodule.mem_dualAnnihilator]
  constructor
  · intro test
    intro pair stable
    rcases pair with ⟨x,y⟩
    have stabilization := (stabilizes_correct G isAdj ch a p q x y).mpr stable
    have passes := test x y
    rw [vanishes, stabilization, evaluates G isAdj ch] at passes
    have zero : toBool (form u v (x,y)) = toBool (0 : Bit) := by simpa using passes
    exact EIGSiteChecks.toBool_injective zero
  · intro member x y
    by_cases stabilizer : (x,y) ∈ ChartTransporters.stabilizer (adjacentAt G ch (p+a) (q+a))
    · have atPair := member (x,y) stabilizer
      simp [vanishes, evaluates G isAdj ch, atPair]
    · have bad := Bool.eq_false_iff.mpr (fun yes => stabilizer ((stabilizes_correct G isAdj ch a p q x y).mp yes))
      simp [vanishes, bad]

end Correct

end RSGPaper.TransporterDual

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTestSemantics

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies

variable {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)

theorem direction_maps (u v : V) :
    (ch.coord v).1 = (ch.coord u).1 + ChartZeroLabels.direction ch u v := by
  simp only [ChartZeroLabels.direction, ← add_assoc, add_self, zero_add]

end RSGPaper.ChartTestSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable section

namespace RSGPaper.ChartLiftSolverSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartPackedEquations
open ChartEquationIndex
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack toBool_add)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "N" => ChartLayout.length (2 ^ ch.d) ch.r rankWidth n
local notation "K" => kernel G isAdj ch mask
local notation "X" => Space N

end Valid

end RSGPaper.ChartLiftSolverSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.ChartLiftSolverSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartPackedEquations
open ChartEquationIndex
open ChartTestSemantics
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack toBool_add)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "N" => ChartLayout.length (2 ^ ch.d) ch.r rankWidth n
local notation "K" => kernel G isAdj ch mask
local notation "decoded" => LinearMap.range (kernel G isAdj ch mask)
local notation "X" => Space N

private theorem bit_zero_eq (a b : Bit) : a + b = 0 ↔ a = b := by
  revert a b
  decide

private theorem label_zero_eq {r : ℕ} {a b : Lab r} (zero : a + b = 0) : a = b := by
  funext j
  exact (bit_zero_eq _ _).mp (congrFun zero j)

private theorem delta_read {d r : ℕ} (a : Pos d) (f : Profile d r) (p : Pos d) (j : Fin r) :
    delta a f p j = f p j + f (p+a) j := rfl

private theorem delta_invariant {d r : ℕ} (a : Pos d) (f : Profile d r) (zero : delta a f = 0) (p : Pos d) :
    f (p+a) = f p := by
  apply Eq.symm
  apply label_zero_eq
  exact congrFun zero p

private theorem involution_row (u v : Fin n) (edge : G.Adj u v) (p : Pos ch.d) (j : Fin ch.r) (x : X) :
    rowValue G isAdj ch mask (.involution u v p j) x =
      edgeAt G isAdj ch mask u v p x j +
        edgeAt G isAdj ch mask u v (p + ChartZeroLabels.direction ch u v) x j := by
  rw [rowValue, if_pos edge]
  rfl

private theorem endpoint_row (u v : Fin n) (edge : G.Adj u v) (j : Fin ch.r) (x : X) :
    rowValue G isAdj ch mask (.endpoint u v j) x = edgeAt G isAdj ch mask u v (ch.coord u).1 x j := by
  rw [rowValue, if_pos edge]
  rfl

private theorem endpoint_rhs (u v : Fin n) (edge : G.Adj u v) (j : Fin ch.r) :
    rowRhs G isAdj ch (.endpoint u v j) = ((ch.coord u).2 + (ch.coord v).2) j := by
  rw [rowRhs, if_pos edge]

private theorem edge_conditions {d r : ℕ} (f : Profile d r) (a p dest : Pos d)
    (s t : Lab r) (adjacent : dest = p+a) (involution : ∀ x j, f x j + f (x+a) j = 0)
    (forwards : f p = s+t) : delta a f = 0 ∧ f p = s+t ∧ f dest = t+s := by
  have square : delta a f = 0 := by
    funext x i
    rw [delta_read]
    exact involution x i
  refine ⟨square,forwards,?_⟩
  calc
    _ = f (p+a) := congrArg f adjacent
    _ = f p := delta_invariant a f square p
    _ = _ := forwards.trans (add_comm s t)

private def edgeProfile (u v : Fin n) (x : X) : Profiles ch :=
  let values := extract G isAdj ch mask x
  values.1 (ChartZeroLabels.direction ch u v) + K (values.2.2.2 (u,v))

private theorem edgeProfile_read (u v : Fin n) (x : X) (p : Pos ch.d) (j : Fin ch.r) :
    edgeProfile G isAdj ch mask u v x p j = edgeAt G isAdj ch mask u v p x j := by
  simp only [edgeProfile, extract, Pi.add_apply, edgeAt, LinearMap.add_apply,
    LinearMap.comp_apply, kernelAt, LinearMap.proj_apply, liftAt]

private theorem swaps_from_rows (x : X)
    (rows : ∀ e : RowTag ch, rowValue G isAdj ch mask e x = rowRhs G isAdj ch e)
    (u v : Fin n) (edge : G.Adj u v) :
    let a := ChartZeroLabels.direction ch u v
    let f := edgeProfile G isAdj ch mask u v x
    delta a f = 0 ∧ f (ch.coord u).1 = (ch.coord u).2 + (ch.coord v).2 ∧
      f (ch.coord v).1 = (ch.coord v).2 + (ch.coord u).2 := by
  let a := ChartZeroLabels.direction ch u v
  let f := edgeProfile G isAdj ch mask u v x
  have squared (p : Pos ch.d) (j : Fin ch.r) : f p j + f (p+a) j = 0 := by
    change edgeProfile G isAdj ch mask u v x p j +
      edgeProfile G isAdj ch mask u v x (p+a) j = 0
    rw [edgeProfile_read G isAdj ch mask u v x p j, edgeProfile_read G isAdj ch mask u v x (p+a) j]
    calc
      _ = rowValue G isAdj ch mask (.involution u v p j) x :=
        (involution_row G isAdj ch mask u v edge p j x).symm
      _ = rowRhs G isAdj ch (.involution u v p j) := rows _
      _ = 0 := rfl
  have endpoint : f (ch.coord u).1 = (ch.coord u).2 + (ch.coord v).2 := by
    funext j
    calc
      _ = edgeAt G isAdj ch mask u v (ch.coord u).1 x j :=
        edgeProfile_read G isAdj ch mask u v x (ch.coord u).1 j
      _ = rowValue G isAdj ch mask (.endpoint u v j) x :=
        (endpoint_row G isAdj ch mask u v edge j x).symm
      _ = rowRhs G isAdj ch (.endpoint u v j) := rows _
      _ = _ := endpoint_rhs G isAdj ch u v edge j
  exact edge_conditions f a _ _ _ _ (ChartTestSemantics.direction_maps ch u v) squared endpoint

private theorem zero_row_read (x : X) (p : Pos ch.d) (j : Fin ch.r) :
    let values := extract G isAdj ch mask x
    rowValue G isAdj ch mask (.zero p j) x = values.1 0 p j + K values.2.1 p j := by
  simp only [rowValue, zeroAt, extract, kernelAt, liftAt, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply]

private theorem closure_row_read (x : X) (a b p : Pos ch.d) (j : Fin ch.r) :
    let values := extract G isAdj ch mask x
    rowValue G isAdj ch mask (.closure a b p j) x =
      ((values.1 b + ChartActions.shiftProfile ch b (values.1 a) + values.1 (a+b)) p) j +
        K (values.2.2.1 (a,b)) p j := by
  simp only [rowValue, closureAt, extract, kernelAt, liftAt, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply, ChartActions.shiftProfile]

private theorem zero_rhs (p : Pos ch.d) (j : Fin ch.r) :
    rowRhs G isAdj ch (.zero p j) = 0 := rfl

private theorem closure_rhs (a b p : Pos ch.d) (j : Fin ch.r) :
    rowRhs G isAdj ch (.closure a b p j) = 0 := rfl

private theorem involution_rhs (u v : Fin n) (p : Pos ch.d) (j : Fin ch.r) :
    rowRhs G isAdj ch (.involution u v p j) = 0 := rfl

theorem rows_are_conditions (x : X) :
    (∀ e : RowTag ch, rowValue G isAdj ch mask e x = rowRhs G isAdj ch e) ↔
    LinearConditions G ch K (chosenBase G isAdj ch) (extract G isAdj ch mask x) := by
  constructor
  · intro all
    refine ⟨?_,?_,?_,?_⟩
    · intro a p t functional belongs
      obtain ⟨c,e,rfl⟩ := TransporterDual.form_surjective ch.r functional
      have yes : constrained G isAdj ch a p t c e = true :=
        (TransporterDual.dual_correct G isAdj ch a p t c e).mpr belongs
      simpa [rowValue, rowRhs, yes, liftAt, extract] using all (.transport a p t c e)
    · funext p j
      have result := all (.zero p j)
      rw [zero_row_read G isAdj ch mask x p j, zero_rhs G isAdj ch p j] at result
      exact (bit_zero_eq _ _).mp result
    · intro a b
      funext p j
      have result := all (.closure a b p j)
      rw [closure_row_read G isAdj ch mask x a b p j, closure_rhs G isAdj ch a b p j] at result
      exact (bit_zero_eq _ _).mp result
    · intro u v edge
      exact swaps_from_rows G isAdj ch mask x all u v edge
  · intro conditions
    obtain ⟨graph, zero, closure, exchanges⟩ := conditions
    intro e
    cases e with
    | transport a p t c e =>
      by_cases yes : constrained G isAdj ch a p t c e = true
      · have mem := (TransporterDual.dual_correct G isAdj ch a p t c e).mp yes
        simpa [rowValue, rowRhs, yes, liftAt, extract] using graph a p t (TransporterDual.form c e) mem
      · simp [rowValue,rowRhs,yes]
    | zero p j =>
      rw [zero_row_read G isAdj ch mask x p j, zero_rhs G isAdj ch p j]
      exact (bit_zero_eq _ _).mpr (congrArg (fun f : Profiles ch => f p j) zero)
    | closure a b p j =>
      rw [closure_row_read G isAdj ch mask x a b p j, closure_rhs G isAdj ch a b p j]
      exact (bit_zero_eq _ _).mpr (congrArg (fun f : Profiles ch => f p j) (closure a b))
    | involution u v p j =>
      by_cases edge : G.Adj u v
      · let a := ChartZeroLabels.direction ch u v
        let f := edgeProfile G isAdj ch mask u v x
        have square : delta a f = 0 := by
          simpa only [a,f,edgeProfile] using (exchanges u v edge).1
        have point := congrArg (fun h : Profiles ch => h p j) square
        change delta a f p j = 0 at point
        rw [delta_read] at point
        calc
          _ = edgeAt G isAdj ch mask u v p x j + edgeAt G isAdj ch mask u v (p+a) x j :=
            involution_row G isAdj ch mask u v edge p j x
          _ = f p j + f (p+a) j := congrArg₂ (· + ·)
            (edgeProfile_read G isAdj ch mask u v x p j).symm (edgeProfile_read G isAdj ch mask u v x (p+a) j).symm
          _ = 0 := point
          _ = _ := rfl
      · rw [rowValue, if_neg edge, involution_rhs G isAdj ch u v p j]
        rfl
    | endpoint u v j =>
      by_cases edge : G.Adj u v
      · let f := edgeProfile G isAdj ch mask u v x
        have forward : f (ch.coord u).1 = (ch.coord u).2 + (ch.coord v).2 := by
          simpa only [f,edgeProfile] using (exchanges u v edge).2.1
        calc
          _ = edgeAt G isAdj ch mask u v (ch.coord u).1 x j := endpoint_row G isAdj ch mask u v edge j x
          _ = f (ch.coord u).1 j := (edgeProfile_read G isAdj ch mask u v x (ch.coord u).1 j).symm
          _ = ((ch.coord u).2 + (ch.coord v).2) j := congrFun forward j
          _ = _ := (endpoint_rhs G isAdj ch u v edge j).symm
      · rw [rowValue, if_neg edge, rowRhs, if_neg edge]
        rfl

end Valid

end RSGPaper.ChartLiftSolverSemantics

end

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartFactors
open RSGPaper.ChartLinearLifts RSGPaper.ChartPackedSemantics RSGPaper.ChartTransporters
open RSGPaper.ChartPackedEquations RSGPaper.ChartPackedLifts RSGPaper.ChartModelBits RSGPaper.ChartNumericInput
open RSGPaper.ChartLiftSolverSemantics
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (mask : ℕ) (x : Space (RSGPaper.ChartLayout.length (2 ^ ch.d) ch.r (nkernel (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) n)) :
    (∀ e : RowTag ch, rowValue G isAdj ch mask e x = rowRhs G isAdj ch e) ↔
    LinearConditions G ch (kernel G isAdj ch mask) (chosenBase G isAdj ch) (extract G isAdj ch mask x) :=
  RSGPaper.ChartLiftSolverSemantics.rows_are_conditions G isAdj ch mask x
