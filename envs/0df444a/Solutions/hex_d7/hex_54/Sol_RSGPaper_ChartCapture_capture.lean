-- Prove2me | solution 1 for RSGPaper.ChartCapture.capture
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T06:31:23.438072+00:00
-- url     : https://prove2.me/submissions/7d973652-8757-4937-a553-5d3561adcfa4

import Definitions.hex_74.hex_e2.Def_rsg_paper_chart_semantics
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

theorem pack_exists {n : ℕ} (a : Word) (length : a.length = n) : ∃ x : Bits n, pack x = a := by
  subst n
  refine ⟨fun i => fromBool (a.get i), ?_⟩
  simp [pack]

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

theorem testBit_value (xs : List Bool) (i : ℕ) : (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    cases i with
    | zero =>
      rw [Word.value_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [Word.value_cons, Nat.testBit_succ]
      have divided : (b.toNat + 2 * Word.value xs) / 2 = Word.value xs := by
        have bound := toNat_le_one b
        omega
      rw [divided, ih i]
      rfl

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

namespace RSGPaper.ChartTime

open RSGRecognition

theorem binary_generator_count (d r : ℕ) :
    r * 2 ^ d + d + 1 ≤ 2 ^ (d + r) := by
  have width (i : ℕ) : i + 1 ≤ 2 ^ i := by
    induction i with
    | zero => decide
    | succ i ih =>
      have positive : 0 < 2 ^ i := Nat.two_pow_pos i
      rw [pow_succ]
      omega
  calc
    _ = r * 2 ^ d + (d + 1) := by omega
    _ ≤ r * 2 ^ d + 2 ^ d := Nat.add_le_add_left (width d) _
    _ = 2 ^ d * (r + 1) := by ring
    _ ≤ 2 ^ d * 2 ^ r := Nat.mul_le_mul_left _ (width r)
    _ = _ := (pow_add _ _ _).symm

end RSGPaper.ChartTime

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

namespace RSGPaper.ChartBudget

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

theorem dimension_bounds (w : RSGRecognition.Word) :
    d (read w) ≤ w.length ∧ r (read w) ≤ w.length := by
  let chart := (ChartParser.split w).2
  have chartBound : chart.length ≤ w.length := by
    simp only [chart, ChartParser.split, ChartParser.payload, List.length_drop]
    omega
  have payloadBound : (ChartParser.payload chart).length ≤ chart.length := by
    simp only [ChartParser.payload, List.length_drop]
    omega
  exact ⟨List.findIdx_le_length.trans chartBound,
    List.findIdx_le_length.trans (payloadBound.trans chartBound)⟩

theorem cap_power (w : RSGRecognition.Word) : cap w = 2 ^ inputSlots w := by
  simp [cap, powerOfTwo_value]

end RSGPaper.ChartBudget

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

namespace RSGPaper.ChartDirections

variable {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)

theorem directions_span (connected : G.Connected) :
    Submodule.span (ZMod 2) (dirs G ch) = ⊤ := by
  have walk {x y : V} (p : G.Walk x y) :
      (ch.coord y).1 - (ch.coord x).1 ∈ Submodule.span (ZMod 2) (dirs G ch) := by
    induction p with
    | nil => rw [sub_self]; exact Submodule.zero_mem _
    | @cons x z y edge _ ih =>
      have next : (ch.coord z).1 - (ch.coord x).1 ∈ dirs G ch := ⟨x, z, edge, by abel⟩
      have eq : (ch.coord y).1 - (ch.coord x).1 =
          ((ch.coord y).1 - (ch.coord z).1) + ((ch.coord z).1 - (ch.coord x).1) := by abel
      rw [eq]
      exact Submodule.add_mem _ ih (Submodule.subset_span next)
  apply top_unique
  intro a _
  obtain ⟨path⟩ := connected.preconnected (ch.coord.symm (0, 0)) (ch.coord.symm (a, 0))
  simpa only [Equiv.apply_symm_apply, sub_zero] using walk path

theorem edge_basis (connected : G.Connected) :
    ∃ basis : Module.Basis (Fin ch.d) (ZMod 2) (Pos ch.d),
      ∀ j, basis j ∈ dirs G ch := by
  classical
  obtain ⟨t, inside, spanning, independent⟩ := exists_linearIndependent (ZMod 2) (dirs G ch)
  have span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range fun x : t => (x : Pos ch.d)) := by
    rw [Subtype.range_coe, spanning, directions_span G ch connected]
  let basis := Module.Basis.mk independent span
  letI : Fintype t := Fintype.ofFinite t
  have dimension : Fintype.card t = ch.d := by
    rw [← Module.finrank_eq_card_basis basis]
    simp [Pos]
  let e : t ≃ Fin ch.d := Fintype.equivOfCardEq (by simpa using dimension)
  refine ⟨basis.reindex e, ?_⟩
  intro j
  rw [Module.Basis.reindex_apply]
  simpa only [basis, Module.Basis.mk_apply] using inside (e.symm j).property

end RSGPaper.ChartDirections

end

section

set_option autoImplicit false

namespace RSGPaper.ChartFactors

open Module

def pad {k r : ℕ} (_bound : k ≤ r) : Space k →ₗ[Bit] Space r :=
  LinearMap.pi fun i => if hi : i.val < k then LinearMap.proj ⟨i.val, hi⟩ else 0

def trim {k r : ℕ} (bound : k ≤ r) : Space r →ₗ[Bit] Space k :=
  LinearMap.pi fun i => LinearMap.proj (i.castLE bound)

theorem trim_pad {k r : ℕ} (bound : k ≤ r) (v : Space k) : trim bound (pad bound v) = v := by
  funext i
  simp only [trim, pad, LinearMap.pi_apply, LinearMap.proj_apply]
  have bound' : (i.castLE bound).val < k := i.isLt
  rw [dif_pos bound', LinearMap.proj_apply]
  rfl

theorem factor {m r : ℕ} (f : Space m →ₗ[Bit] Space m) (rank : finrank Bit f.range ≤ r) :
    ∃ e : Space r →ₗ[Bit] Space m, ∃ p : Space m →ₗ[Bit] Space r, f = e.comp p := by
  let k := finrank Bit f.range
  have space_dim : finrank Bit (Space k) = k := by simp [Space]
  let eq : f.range ≃ₗ[Bit] Space k :=
    LinearEquiv.ofFinrankEq f.range (Space k) space_dim.symm
  refine ⟨f.range.subtype.comp (eq.symm.toLinearMap.comp (trim rank)),
    (pad rank).comp (eq.toLinearMap.comp f.rangeRestrict), ?_⟩
  apply DFunLike.ext
  intro x
  change f x = (eq.symm (trim rank (pad rank (eq (f.rangeRestrict x))))).val
  rw [trim_pad, eq.symm_apply_apply]
  rfl

end RSGPaper.ChartFactors

end

section

set_option autoImplicit false

namespace RSGPaper.ChartKernelModels

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartTestSemantics
open ChartFactors

variable {V : Type} (ch : BinaryChart V)

def chosenMap {m : ℕ} (A : Fin ch.d → Space m →ₗ[Bit] Space m)
    (bits : Space ch.d) (indices : List (Fin ch.d)) (z : Space m) : Space m :=
  indices.foldr (fun i w => if bits i = 0 then w else A i w) z

noncomputable def stepSum (basis : Module.Basis (Fin ch.d) Bit (Pos ch.d)) (bits : Space ch.d)
    (indices : List (Fin ch.d)) : Pos ch.d :=
  (indices.map fun i => bits i • basis i).sum

noncomputable def modelProfile {m : ℕ} (basis : Module.Basis (Fin ch.d) Bit (Pos ch.d))
    (A : Fin ch.d → Space m →ₗ[Bit] Space m) (B : Space m →ₗ[Bit] Lab ch.r)
    (z : Space m) : Profiles ch :=
  fun p => B (chosenMap ch A (fun i => basis.repr p i) (List.finRange ch.d) z)

private theorem sum_ofFn {A : Type} [AddCommMonoid A] (n : ℕ) (g : Fin n → A) :
    (List.ofFn g).sum = ∑ i, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem stepSum_all (basis : Module.Basis (Fin ch.d) Bit (Pos ch.d)) (p : Pos ch.d) :
    stepSum ch basis (fun i => basis.repr p i) (List.finRange ch.d) = p := by
  rw [stepSum, List.finRange, List.map_ofFn, sum_ofFn]
  exact basis.sum_repr p

def shiftD {D : Kernel ch} (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (a : Pos ch.d) : D →ₗ[Bit] D where
  toFun f := ⟨shiftProfile ch a f.val, invariant a f.val f.property⟩
  map_add' f g := Subtype.ext (shift_add ch a f.val g.val)
  map_smul' a f := Subtype.ext rfl

theorem shiftD_zero {D : Kernel ch} (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (f : D) : shiftD ch invariant 0 f = f := by
  apply Subtype.ext
  funext p
  simp [shiftD, shiftProfile]

theorem shiftD_add {D : Kernel ch} (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (a b : Pos ch.d) (f : D) : shiftD ch invariant (a + b) f = shiftD ch invariant a (shiftD ch invariant b f) := by
  apply Subtype.ext
  funext p
  change f.val (p + (a + b)) = f.val (p + a + b)
  rw [add_assoc]

def parameterShift {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m)
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (a : Pos ch.d) : Space m →ₗ[Bit] Space m :=
  code.toLinearMap.comp ((shiftD ch invariant a).comp code.symm.toLinearMap)

theorem parameterShift_apply {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m)
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (a : Pos ch.d) (f : D) :
    parameterShift ch code invariant a (code f) = code (shiftD ch invariant a f) := by
  simp [parameterShift]

theorem parameterShift_square {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m)
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (a : Pos ch.d) (z : Space m) :
    parameterShift ch code invariant a (parameterShift ch code invariant a z) = z := by
  obtain ⟨f, rfl⟩ := code.surjective z
  rw [parameterShift_apply, parameterShift_apply, ← shiftD_add, add_self, shiftD_zero]

theorem parameterShift_commute {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m)
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (a b : Pos ch.d) (z : Space m) :
    parameterShift ch code invariant a (parameterShift ch code invariant b z) =
      parameterShift ch code invariant b (parameterShift ch code invariant a z) := by
  obtain ⟨f, rfl⟩ := code.surjective z
  simp only [parameterShift_apply, ← shiftD_add]
  rw [add_comm a b]

theorem neg_profile (f : Profiles ch) : -f = f := by
  calc
    -f = -f + (f + f) := by rw [add_self, add_zero]
    _ = f := by rw [← add_assoc, neg_add_cancel, zero_add]

theorem parameterShift_rank {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m)
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (a : Pos ch.d) :
    Module.finrank Bit (parameterShift ch code invariant a - LinearMap.id).range =
      Module.finrank Bit (D.map (delta a)) := by
  let diff := parameterShift ch code invariant a - LinearMap.id
  let decode := D.subtype.comp code.symm.toLinearMap
  have injection : Function.Injective decode := Subtype.val_injective.comp code.symm.injective
  have reads (f : D) : decode (diff (code f)) = delta a f.val := by
    change (code.symm (parameterShift ch code invariant a (code f) - code f)).val = _
    rw [parameterShift_apply, ← map_sub, LinearEquiv.symm_apply_apply]
    change shiftProfile ch a f.val - f.val = _
    rw [sub_eq_add_neg, neg_profile ch, add_comm]
    rfl
  have range : diff.range.map decode = D.map (delta a) := by
    ext g
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨f, rfl⟩ := code.surjective z
      exact ⟨f.val, f.property, (reads f).symm⟩
    · rintro ⟨f, inside, rfl⟩
      exact ⟨diff (code ⟨f, inside⟩), ⟨_, rfl⟩, reads ⟨f, inside⟩⟩
  change Module.finrank Bit diff.range = _
  rw [← range]
  exact (Submodule.equivMapOfInjective decode injection diff.range).finrank_eq

theorem chosenMap_actual {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m)
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (basis : Module.Basis (Fin ch.d) Bit (Pos ch.d)) (bits : Space ch.d)
    (indices : List (Fin ch.d)) (f : D) :
    chosenMap ch (fun i => parameterShift ch code invariant (basis i)) bits indices (code f) =
      code (shiftD ch invariant (stepSum ch basis bits indices) f) := by
  induction indices with
  | nil =>
    simp [chosenMap, stepSum, shiftD_zero]
  | cons i is ih =>
    simp only [chosenMap, List.foldr_cons]
    change (if bits i = 0 then chosenMap ch _ bits is (code f)
      else parameterShift ch code invariant (basis i) (chosenMap ch _ bits is (code f))) = _
    rw [ih]
    have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases binary (bits i) with isZero | isOne
    · simp [stepSum, isZero]
    · have nonzero : bits i ≠ 0 := isOne.trans_ne (by decide)
      rw [if_neg nonzero, parameterShift_apply, ← shiftD_add]
      simp [stepSum, isOne]

def rootRead {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m) : Space m →ₗ[Bit] Lab ch.r :=
  (LinearMap.proj 0).comp (D.subtype.comp code.symm.toLinearMap)

theorem actual_model {D : Kernel ch} {m : ℕ} (code : D ≃ₗ[Bit] Space m)
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (basis : Module.Basis (Fin ch.d) Bit (Pos ch.d)) (z : Space m) :
    modelProfile ch basis (fun i => parameterShift ch code invariant (basis i)) (rootRead ch code) z =
      (code.symm z).val := by
  obtain ⟨f, rfl⟩ := code.surjective z
  funext p
  unfold modelProfile
  rw [chosenMap_actual, stepSum_all]
  simp [rootRead, shiftD, shiftProfile]

theorem factor_model {D : Kernel ch}
    (invariant : ∀ a (f : Profiles ch), f ∈ D → shiftProfile ch a f ∈ D)
    (basis : Module.Basis (Fin ch.d) Bit (Pos ch.d))
    (bounds : ∀ i, Module.finrank Bit (D.map (delta (basis i))) ≤ ch.r) :
    let m := Module.finrank Bit D
    ∃ (left : Fin ch.d → Space ch.r →ₗ[Bit] Space m)
      (right : Fin ch.d → Space m →ₗ[Bit] Space ch.r)
      (eval : Space m →ₗ[Bit] Lab ch.r),
      let A (i : Fin ch.d) : Space m →ₗ[Bit] Space m := LinearMap.id + (left i).comp (right i)
      (∀ i z, A i (A i z) = z) ∧ (∀ i j z, A i (A j z) = A j (A i z)) ∧
        Function.Injective (modelProfile ch basis A eval) ∧
        Set.range (modelProfile ch basis A eval) = (D : Set (Profiles ch)) := by
  classical
  dsimp
  let m := Module.finrank Bit D
  have dim : Module.finrank Bit (Space m) = m := by simp [Space]
  let code : D ≃ₗ[Bit] Space m := LinearEquiv.ofFinrankEq D (Space m) dim.symm
  let shift := fun i : Fin ch.d => parameterShift ch code invariant (basis i)
  have rank (i : Fin ch.d) : Module.finrank Bit (shift i - LinearMap.id).range ≤ ch.r := by
    simpa only [shift, parameterShift_rank] using bounds i
  have existsFactor (i : Fin ch.d) := factor (shift i - LinearMap.id) (rank i)
  choose left right factors using existsFactor
  have agrees (i : Fin ch.d) : LinearMap.id + (left i).comp (right i) = shift i := by
    rw [← factors, sub_eq_add_neg]
    abel
  refine ⟨left, right, rootRead ch code, ?_⟩
  let A (i : Fin ch.d) : Space m →ₗ[Bit] Space m := LinearMap.id + (left i).comp (right i)
  change (∀ i z, A i (A i z) = z) ∧ (∀ i j z, A i (A j z) = A j (A i z)) ∧
    Function.Injective (modelProfile ch basis A (rootRead ch code)) ∧
    Set.range (modelProfile ch basis A (rootRead ch code)) = (D : Set (Profiles ch))
  rw [show A = shift from funext agrees]
  refine ⟨fun i => parameterShift_square ch code invariant (basis i), ?_, ?_, ?_⟩
  · intro i j
    exact parameterShift_commute ch code invariant (basis i) (basis j)
  · intro x y eq
    rw [actual_model, actual_model] at eq
    exact code.symm.injective (Subtype.ext eq)
  · ext f
    constructor
    · rintro ⟨z, rfl⟩
      rw [actual_model]
      exact (code.symm z).property
    · intro member
      refine ⟨code ⟨f, member⟩, ?_⟩
      rw [actual_model, LinearEquiv.symm_apply_apply]

end RSGPaper.ChartKernelModels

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
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.ChartBasisEncoding

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedSemantics
open ChartModelSemantics
open EIGSiteChecks (toBool fromBool_toBool)
open EIGLinearSystem (pack basis apply_basis)
open TransporterDual (lowBits encoded_bit)
open OAI.MetricKMedian.Binary

def map (d r : ℕ) (A : Space d →ₗ[Bit] Space r) (i j : ℕ) : Bool :=
  if hi : i < r then
    if hj : j < d then toBool (A (basis ⟨j,hj⟩) ⟨i,hi⟩) else false
  else false

theorem map_read {d r : ℕ} (A : Space d →ₗ[Bit] Space r) (i : Fin r) (j : Fin d) :
    map d r A i.val j.val = toBool (A (basis j) i) := by simp [map, i.isLt, j.isLt]

theorem matrix_reads {d r : ℕ} (A : Space d →ₗ[Bit] Space r) (f : ℕ → ℕ → Bool)
    (agree : ∀ (i : Fin r) (j : Fin d), f i.val j.val = toBool (A (basis j) i)) :
    matrixMap r d f = A := by
  apply DFunLike.ext
  intro x
  funext i
  rw [matrixMap_entry]
  simp only [agree, fromBool_toBool]
  exact (apply_basis ((LinearMap.proj i).comp A) x).symm

theorem lowBits_packed {d : ℕ} (fuel : List Bool) (width : fuel.length = d) (z : Space d) :
    lowBits fuel (vectorCode z) = pack z := by
  subst d
  rw [lowBits, MatrixBits.ofFn_map_range, pack]
  congr 1
  funext i
  exact encoded_bit z i

def basisLinear {d : ℕ} (b : Module.Basis (Fin d) Bit (Space d)) : Space d →ₗ[Bit] Space d :=
  b.equivFun.symm.toLinearMap

theorem basisLinear_unit {d : ℕ} (b : Module.Basis (Fin d) Bit (Space d)) (i : Fin d) :
    basisLinear b (basis i) = b i := by
  change b.equivFun.symm (basis i) = b i
  apply b.equivFun.injective
  simp [EIGLinearSystem.basis, Module.Basis.equivFun_apply, Module.Basis.repr_self]

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))
variable (mask : ℕ) (b : Module.Basis (Fin ch.d) Bit (Pos ch.d))

local notation "input" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model input mask

theorem position_width : (positionFuel input).length = ch.d := by
  have shown : d input = ch.d := by simp [d, ChartNumericInput.read, ChartParser.parse_correct]
  have bound : ch.d ≤ (fuel input).length := by
    have check := (ChartBudget.dimension_bounds (chartInstanceWord G isAdj ch)).1
    rwa [shown] at check
  simp [positionFuel, shown, Nat.min_eq_left bound]

theorem basisValue_correct
    (fields : ∀ (i j : Fin ch.d), basisBit q i.val j.val = toBool (b j i))
    (z : Space ch.d) :
    ChartModelBits.basisValue q (vectorCode z) = vectorCode (basisLinear b z) := by
  unfold ChartModelBits.basisValue basisApply
  change Word.value (MatrixBits.apply (positionFuel input) (positionFuel input) (basisBit q)
    (lowBits (positionFuel input) (vectorCode z))) = _
  have width := position_width G isAdj ch
  rw [lowBits_packed _ width, numeric_apply_cast _ _ width width, pack_value]
  rw [matrix_reads (basisLinear b) (basisBit q) (fun i j => by rw [fields, basisLinear_unit])]

theorem coefficients_correct
    (fields : ∀ (i j : Fin ch.d), basisBit q i.val j.val = toBool (b j i))
    (p : Pos ch.d) :
    coefficients q (vectorCode p) = vectorCode (b.equivFun p) := by
  let z := b.equivFun p
  have bits : vectorCode z < 2 ^ ch.d := vectorCode_lt z
  unfold coefficients
  change (positions input).findIdx (fun y => decide (ChartModelBits.basisValue q y = vectorCode p)) = vectorCode z
  rw [positions_correct G isAdj ch]
  apply (List.findIdx_eq (by simpa using bits)).mpr
  constructor
  · simp only [List.getElem_range, decide_eq_true_eq, basisValue_correct G isAdj ch mask b fields, basisLinear,
      LinearEquiv.coe_coe, z, LinearEquiv.symm_apply_apply]
  · intro earlier less
    simp only [List.getElem_range]
    have fits : earlier < 2 ^ ch.d := less.trans bits
    obtain ⟨y,encoded⟩ := vectorCode_exists fits
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [← encoded, basisValue_correct G isAdj ch mask b fields, decide_eq_true_eq] at yes
    have eq := vectorCode_injective ch.d yes
    have together : y = z := by
      change b.equivFun.symm y = p at eq
      have h := congrArg b.equivFun eq
      simpa only [LinearEquiv.apply_symm_apply, z] using h
    rw [together] at encoded
    omega

end Valid

end RSGPaper.ChartBasisEncoding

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

end Valid

end RSGPaper.ChartRootSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.ChartMask

open ChartModelBits
open EIGNumericBits
open OAI.MetricKMedian.Binary

theorem window_bit (leadingBits window suffix : List Bool) (j : Fin window.length) :
    (Word.value (leadingBits ++ window ++ suffix)).testBit (leadingBits.length + j.val) = window[j.val] := by
  rw [testBit_value, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left j.isLt, List.getElem?_eq_getElem j.isLt]
  rfl

theorem flat_size {A : Type} {k : ℕ} (block : Fin k → List A) (width : ℕ)
    (size : ∀ i, (block i).length = width) :
    (List.ofFn block).flatten.length = k * width := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, size,
      ih (fun i => block i.succ) (fun i => size i.succ), Nat.succ_mul, add_comm]

theorem flat_bit {k : ℕ} (block : Fin k → List Bool) (width : ℕ)
    (size : ∀ i, (block i).length = width) (i : Fin k) (j : Fin width) :
    ((List.ofFn block).flatten[i.val * width + j.val]?).getD false =
      (block i)[j.val]'(by rw [size]; exact j.isLt) := by
  have row := ChartParser.coordinate_correct block width size i
  have h := congrArg (fun l : List Bool => l[j.val]?.getD false) row
  have below : j.val < (block i).length := by rw [size]; exact j.isLt
  simp only [ChartParser.coordinate, List.getElem?_take, j.isLt, if_true,
    List.getElem?_drop, List.getElem?_eq_getElem below, Option.getD_some] at h
  simpa only [Nat.add_comm] using h

def rectangular (rows cols : ℕ) (bits : ℕ → ℕ → Bool) : List Bool :=
  (List.ofFn fun i : Fin rows => List.ofFn fun j : Fin cols => bits i.val j.val).flatten

@[simp] theorem rectangular_len (rows cols : ℕ) (bits : ℕ → ℕ → Bool) :
    (rectangular rows cols bits).length = rows * cols := by
  unfold rectangular
  exact flat_size _ _ (fun _ => List.length_ofFn)

theorem rectangular_get (rows cols : ℕ) (bits : ℕ → ℕ → Bool) (i : Fin rows) (j : Fin cols) :
    ((rectangular rows cols bits)[i.val * cols + j.val]?).getD false = bits i.val j.val := by
  unfold rectangular
  simpa only [List.getElem_ofFn] using flat_bit
    (fun a : Fin rows => List.ofFn (fun b : Fin cols => bits a.val b.val)) cols (fun _ => List.length_ofFn) i j

def axisBlock (r cap : ℕ) (L R : ℕ → ℕ → Bool) : List Bool :=
  rectangular cap r L ++ rectangular r cap R

@[simp] theorem axisBlock_len (r cap : ℕ) (L R : ℕ → ℕ → Bool) :
    (axisBlock r cap L R).length = 2 * (cap * r) := by
  simp only [axisBlock, List.length_append, rectangular_len]
  ring

def encodeBits (d r size : ℕ) (basis : ℕ → ℕ → Bool)
    (L R : ℕ → ℕ → ℕ → Bool) (B : ℕ → ℕ → Bool) (z : ℕ → Bool) : List Bool :=
  let cap := (d + 1) * r
  rectangular d d (fun j i => basis i j) ++
    (List.ofFn fun i : Fin (cap + 1) => decide (i.val < size)) ++
    (List.ofFn fun i : Fin d => axisBlock r cap (L i.val) (R i.val)).flatten ++
    rectangular r cap B ++
    List.ofFn (fun i : Fin cap => z i.val)

theorem encodeBits_len (d r size : ℕ) (basis : ℕ → ℕ → Bool)
    (L R : ℕ → ℕ → ℕ → Bool) (B : ℕ → ℕ → Bool) (z : ℕ → Bool) :
    (encodeBits d r size basis L R B z).length =
      d * d + ((d + 1) * r + 1) + (2 * d + 1) * ((d + 1) * r) * r + (d + 1) * r := by
  simp only [encodeBits, List.length_append, List.length_ofFn, rectangular_len]
  rw [flat_size _ _ (fun j => axisBlock_len _ _ (L j.val) (R j.val))]
  ring

def mask (d r size : ℕ) (basis : ℕ → ℕ → Bool)
    (L R : ℕ → ℕ → ℕ → Bool) (B : ℕ → ℕ → Bool) (z : ℕ → Bool) : ℕ :=
  Word.value (encodeBits d r size basis L R B z)

theorem mask_bound (d r size : ℕ) (nonzero : r ≠ 0) (basis : ℕ → ℕ → Bool)
    (L R : ℕ → ℕ → ℕ → Bool) (B : ℕ → ℕ → Bool) (z : ℕ → Bool) :
    mask d r size basis L R B z < 2 ^ ChartBudget.slots d r := by
  have h := Word.value_lt (encodeBits d r size basis L R B z)
  simpa only [encodeBits_len, mask, ChartBudget.slots, if_neg nonzero] using h

theorem bounded_dimension (input : ChartNumericInput.Input) (size : ℕ) (bitValue : ℕ)
    (width : (dimensionFuel input).length = maxDim input + 1) (valid : size ≤ maxDim input)
    (display : ∀ j < maxDim input + 1, bitValue.testBit (basisArea input + j) = decide (j < size)) :
    dimension input bitValue = size := by
  unfold dimension
  have sub : size < (List.range (dimensionFuel input).length).length := by simpa [width] using Nat.lt_succ_of_le valid
  apply (List.findIdx_eq sub).mpr
  constructor
  · simp only [List.getElem_range]
    rw [display _ (Nat.lt_succ_of_le valid), decide_eq_false (lt_irrefl size)]
    rfl
  · intro j before
    simp only [List.getElem_range]
    rw [display _ (before.trans (Nat.lt_succ_of_le valid)), decide_eq_true before]
    rfl

theorem optional_window (before field after : List Bool) {j : ℕ} (bound : j < field.length) :
    (Word.value (before ++ field ++ after)).testBit (before.length + j) =
      field[j]?.getD false := by
  rw [testBit_value, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left bound]

theorem rectangular_bound {rows cols : ℕ} (row : Fin rows) (col : Fin cols) :
    row.val * cols + col.val < rows * cols := by
  calc
    _ < row.val * cols + cols := Nat.add_lt_add_left col.isLt _
    _ = (row.val+1) * cols := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ row.isLt

theorem read_rectangle (before after : List Bool) (rows cols : ℕ) (bits : ℕ → ℕ → Bool)
    (i : Fin rows) (j : Fin cols) :
    (Word.value (before ++ rectangular rows cols bits ++ after)).testBit
      (before.length + i.val * cols + j.val) = bits i.val j.val := by
  have h : i.val * cols + j.val < (rectangular rows cols bits).length := by
    rw [rectangular_len]
    exact rectangular_bound i j
  rw [add_assoc, optional_window _ _ _ h]
  exact rectangular_get rows cols bits i j

section Reading

variable (d r size : ℕ) (basis : ℕ → ℕ → Bool) (L R : ℕ → ℕ → ℕ → Bool)
variable (B : ℕ → ℕ → Bool) (z : ℕ → Bool)

local notation "cap" => ((d + 1) * r)
local notation "count" => (2 * (cap * r))
local notation "bits" => encodeBits d r size basis L R B z
local notation "value" => mask d r size basis L R B z
local notation "leadingBits" => rectangular d d (fun j i => basis i j)
local notation "dimensionField" => (List.ofFn fun i : Fin (cap + 1) => decide (Fin.val i < size))
local notation "axes" => List.flatten (List.ofFn fun i : Fin d => axisBlock r cap (L (Fin.val i)) (R (Fin.val i)))
local notation "evaluationField" => rectangular r cap B
local notation "witnessField" => (List.ofFn fun i : Fin cap => z (Fin.val i))

theorem read_basis (i j : Fin d) : (value).testBit (j.val * d + i.val) = basis i.val j.val := by
  have h := read_rectangle [] (dimensionField ++ axes ++ evaluationField ++ witnessField)
    d d (fun j i => basis i j) j i
  simpa [encodeBits, mask, List.append_assoc] using h

theorem read_dimension (i : Fin (cap + 1)) :
    (value).testBit (d * d + i.val) = decide (i.val < size) := by
  have h := window_bit leadingBits dimensionField (axes ++ evaluationField ++ witnessField)
    (Fin.cast (List.length_ofFn (f := fun i : Fin (cap+1) => decide (i.val < size))).symm i)
  simpa only [encodeBits, mask, List.append_assoc, rectangular_len, List.getElem_ofFn, Fin.val_cast] using h

private theorem axes_len : (axes).length = d * count :=
  flat_size _ _ (fun j => axisBlock_len _ _ (L j.val) (R j.val))

theorem read_left (axis : Fin d) (i : Fin cap) (j : Fin r) :
    (value).testBit (d*d + cap+1 + axis.val*count + i.val*r+j.val) = L axis.val i.val j.val := by
  have inside : i.val * r + j.val < count := by
    have normal := rectangular_bound i j
    omega
  let f : Fin count := ⟨_,inside⟩
  have fits : axis.val * count + f.val < (axes).length := by
    rw [axes_len]
    exact rectangular_bound axis f
  have h := optional_window (leadingBits ++ dimensionField) axes (evaluationField ++ witnessField) fits
  have raw := flat_bit (fun i : Fin d => axisBlock r cap (L i.val) (R i.val)) count
    (fun j => axisBlock_len _ _ _ _) axis f
  have inLeft : f.val < (rectangular cap r (L axis.val)).length := by
    rw [rectangular_len]
    exact rectangular_bound i j
  have data : ((axisBlock r cap (L axis.val) (R axis.val))[f.val]?).getD false = L axis.val i.val j.val := by
    rw [axisBlock, List.getElem?_append_left inLeft]
    exact rectangular_get _ _ _ i j
  rw [List.getElem?_eq_getElem (by rw [axisBlock_len]; exact f.isLt), Option.getD_some] at data
  rw [raw,data] at h
  simpa [mask, encodeBits, f, List.append_assoc, Nat.add_assoc] using h

theorem read_right (axis : Fin d) (i : Fin r) (j : Fin cap) :
    (value).testBit (d*d + cap+1 + axis.val*count + cap*r + i.val*cap + j.val) = R axis.val i.val j.val := by
  have inside : cap*r + (i.val * cap + j.val) < count := by
    have normal := rectangular_bound i j
    rw [mul_comm r cap] at normal
    omega
  let f : Fin count := ⟨_,inside⟩
  have fits : axis.val * count + f.val < (axes).length := by
    rw [axes_len]
    exact rectangular_bound axis f
  have h := optional_window (leadingBits ++ dimensionField) axes (evaluationField ++ witnessField) fits
  have raw := flat_bit (fun i : Fin d => axisBlock r cap (L i.val) (R i.val)) count
    (fun j => axisBlock_len _ _ _ _) axis f
  have beyond : (rectangular cap r (L axis.val)).length ≤ f.val := by
    rw [rectangular_len]
    exact Nat.le_add_right _ _
  have data : ((axisBlock r cap (L axis.val) (R axis.val))[f.val]?).getD false = R axis.val i.val j.val := by
    rw [axisBlock, List.getElem?_append_right beyond, rectangular_len]
    change ((rectangular r cap (R axis.val))[cap*r + (i.val*cap+j.val) - cap*r]?).getD false = _
    rw [Nat.add_sub_cancel_left]
    exact rectangular_get _ _ _ i j
  rw [List.getElem?_eq_getElem (by rw [axisBlock_len]; exact f.isLt), Option.getD_some] at data
  rw [raw,data] at h
  simpa [mask, encodeBits, f, List.append_assoc, Nat.add_assoc] using h

theorem read_evaluation (i : Fin r) (j : Fin cap) :
    (value).testBit (d*d + cap+1 + d*count + i.val*cap+j.val) = B i.val j.val := by
  have h := read_rectangle (leadingBits ++ dimensionField ++ axes) witnessField r cap B i j
  simpa only [mask, encodeBits, axes_len, List.append_assoc, List.length_append, List.length_ofFn, rectangular_len, Nat.add_assoc] using h

theorem read_witness (i : Fin cap) :
    (value).testBit (d*d + cap+1 + d*count + cap*r + i.val) = z i.val := by
  have h := window_bit (leadingBits ++ dimensionField ++ axes ++ evaluationField) witnessField []
    (Fin.cast (List.length_ofFn (f := fun i : Fin cap => z i.val)).symm i)
  simpa only [mask, encodeBits, axes_len, List.append_assoc, List.length_append, List.length_ofFn, List.getElem_ofFn, rectangular_len, Nat.add_assoc, Nat.mul_comm r cap, List.append_nil, Fin.val_cast] using h

end Reading

end RSGPaper.ChartMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.ChartEncodedModel

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartPackedSemantics
open ChartModelSemantics
open ChartBasisEncoding
open OAI.MetricKMedian.Binary
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack)
open TransporterDual (labelFuel labelFuel_width encoded_bit)

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "bound" => ((ch.d + 1) * ch.r)

theorem rawD : d data = ch.d := by simp [d, ChartNumericInput.read, ChartParser.parse_correct]
theorem rawR : r data = ch.r := by simp [r, ChartNumericInput.read, ChartParser.parse_correct]
theorem rawCap : maxDim data = bound := by simp only [maxDim, rawD G isAdj ch, rawR G isAdj ch]

theorem room : bound + 1 ≤ (fuel data).length := by
  have dl : ch.d + 1 ≤ 2 ^ ch.d := Nat.lt_two_pow_self
  calc
    bound + 1 = ch.r * (ch.d + 1) + 1 := by rw [mul_comm]
    _ ≤ ch.r * 2 ^ ch.d + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ dl) _
    _ ≤ ch.r * 2 ^ ch.d + ch.d + 1 := by omega
    _ ≤ _ := (ChartTime.binary_generator_count ch.d ch.r).trans
      ((ChartTime.chart_card ch).symm.trans_le (order_le_length G isAdj ch))

variable {k : ℕ} (b : Module.Basis (Fin ch.d) Bit (Pos ch.d))
  (L : Fin ch.d → Space ch.r →ₗ[Bit] Space k)
  (R : Fin ch.d → Space k →ₗ[Bit] Space ch.r) (B : Space k →ₗ[Bit] Lab ch.r) (z : Space k)

def axisMaps {c w : ℕ} (A : Fin ch.d → Space c →ₗ[Bit] Space w) (a i j : ℕ) : Bool :=
  if h : a < ch.d then ChartBasisEncoding.map c w (A ⟨a,h⟩) i j else false

theorem axisMaps_read {c w : ℕ} (A : Fin ch.d → Space c →ₗ[Bit] Space w)
    (a : Fin ch.d) (i : Fin w) (j : Fin c) :
    axisMaps ch A a.val i.val j.val = toBool (A a (EIGLinearSystem.basis j) i) := by
  simp only [axisMaps, a.isLt, dite_true, ChartBasisEncoding.map_read]

def witnessBits {w : ℕ} (x : Space w) (i : ℕ) : Bool :=
  if h : i < w then toBool (x ⟨i,h⟩) else false

def packed : ℕ :=
  ChartMask.mask ch.d ch.r k (ChartBasisEncoding.map ch.d ch.d (basisLinear b))
    (axisMaps ch L) (axisMaps ch R) (ChartBasisEncoding.map k ch.r B) (witnessBits z)

local notation "maskBits" => packed ch b L R B z
local notation "q" => model data maskBits
local notation "onBits" => (ChartBasisEncoding.map ch.d ch.d (basisLinear b))
local notation "leftBits" => (axisMaps ch L)
local notation "rightBits" => (axisMaps ch R)
local notation "readBits" => (ChartBasisEncoding.map k ch.r B)

theorem cap_fit (hr : ch.r ≠ 0) : maskBits < ChartBudget.cap (chartInstanceWord G isAdj ch) := by
  rw [ChartBudget.cap_power, ChartBudget.inputSlots, rawD G isAdj ch, rawR G isAdj ch]
  exact ChartMask.mask_bound ch.d ch.r k hr onBits leftBits rightBits readBits (witnessBits z)

theorem dimension_read (valid : k ≤ bound) : q.2.2 = k := by
  change dimension data maskBits = k
  have width : (dimensionFuel data).length = maxDim data + 1 := by
    rw [dimensionFuel, List.length_take, Nat.min_eq_left]
    simpa only [rawCap G isAdj ch] using room G isAdj ch
  refine ChartMask.bounded_dimension data k maskBits width (by simpa only [rawCap G isAdj ch]) ?_
  intro j fits
  rw [rawCap G isAdj ch] at fits
  simpa only [basisArea, rawD G isAdj ch, packed] using
    ChartMask.read_dimension ch.d ch.r k onBits leftBits rightBits readBits (witnessBits z) ⟨j,fits⟩

theorem kernelWidth (valid : k ≤ bound) : nkernel q = k := by
  change ((fuel data).take q.2.2).length = k
  rw [dimension_read G isAdj ch b L R B z valid, List.length_take, Nat.min_eq_left]
  exact valid.trans ((Nat.le_succ _).trans (room G isAdj ch))

theorem basis_fields (i j : Fin ch.d) : basisBit q i.val j.val = toBool (b j i) := by
  change (maskBits).testBit (j.val * d data + i.val) = _
  rw [rawD G isAdj ch, packed, ChartMask.read_basis, ChartBasisEncoding.map_read, basisLinear_unit]

theorem left_fields (valid : k ≤ bound) (a : Fin ch.d) (i : Fin k) (j : Fin ch.r) :
    leftBit q a.val i.val j.val = toBool (L a (EIGLinearSystem.basis j) i) := by
  have same := ChartMask.read_left ch.d ch.r k onBits leftBits rightBits readBits
    (witnessBits z) a (Fin.castLE valid i) j
  have reads := axisMaps_read ch L a i j
  rw [leftBit, axisBase, matrixBase, blockSize, basisArea]
  change (maskBits).testBit
    (d data * d data + maxDim data + 1 + a.val * (2 * (maxDim data * r data)) + i.val * r data + j.val) = _
  rw [rawD G isAdj ch, rawR G isAdj ch, rawCap G isAdj ch]
  exact same.trans reads

theorem right_fields (valid : k ≤ bound) (a : Fin ch.d) (i : Fin ch.r) (j : Fin k) :
    rightBit q a.val i.val j.val = toBool (R a (EIGLinearSystem.basis j) i) := by
  have same := ChartMask.read_right ch.d ch.r k onBits leftBits rightBits readBits
    (witnessBits z) a i (Fin.castLE valid j)
  have reads := axisMaps_read ch R a i j
  rw [rightBit, axisBase, matrixBase, blockSize, basisArea]
  change (maskBits).testBit
    (d data * d data + maxDim data + 1 + a.val * (2 * (maxDim data * r data)) +
      maxDim data * r data + i.val * maxDim data + j.val) = _
  rw [rawD G isAdj ch, rawR G isAdj ch, rawCap G isAdj ch]
  exact same.trans reads

theorem read_fields (valid : k ≤ bound) (i : Fin ch.r) (j : Fin k) :
    readBit q i.val j.val = toBool (B (EIGLinearSystem.basis j) i) := by
  have same := ChartMask.read_evaluation ch.d ch.r k onBits leftBits rightBits readBits
    (witnessBits z) i (Fin.castLE valid j)
  have reads := ChartBasisEncoding.map_read B i j
  rw [readBit, readBase, axisBase, matrixBase, blockSize, basisArea]
  change (maskBits).testBit
    (d data * d data + maxDim data + 1 + d data * (2 * (maxDim data * r data)) + i.val * maxDim data + j.val) = _
  rw [rawD G isAdj ch, rawR G isAdj ch, rawCap G isAdj ch]
  exact same.trans reads

theorem read_witness (valid : k ≤ bound) : witnessVector q = pack z := by
  rw [witnessVector, show (kernelFuel q).length = k from kernelWidth G isAdj ch b L R B z valid,
    MatrixBits.ofFn_map_range, EIGLinearSystem.pack]
  congr 1
  funext i
  have same := ChartMask.read_witness ch.d ch.r k onBits leftBits rightBits readBits
    (witnessBits z) (Fin.castLE valid i)
  rw [witnessBase, readBase, axisBase, matrixBase, blockSize, basisArea]
  change (maskBits).testBit
    (d data * d data + maxDim data + 1 + d data * (2 * (maxDim data * r data)) + maxDim data * r data + i.val) = _
  rw [rawD G isAdj ch, rawR G isAdj ch, rawCap G isAdj ch]
  apply same.trans
  change witnessBits z i.val = _
  simp only [witnessBits, i.isLt, dite_true]

end Valid

end RSGPaper.ChartEncodedModel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.ChartEncodedProfiles

open RSGRecognition
open ChartFactors
open ChartTransporters
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartPackedSemantics
open ChartModelSemantics
open ChartBasisEncoding
open ChartEncodedModel
open ChartKernelModels
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack pack_exists)
open TransporterDual (labelFuel labelFuel_width encoded_bit)
open OAI.MetricKMedian.Binary

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))
variable {k : ℕ} (b : Module.Basis (Fin ch.d) Bit (Pos ch.d))
  (L : Fin ch.d → Space ch.r →ₗ[Bit] Space k)
  (R : Fin ch.d → Space k →ₗ[Bit] Space ch.r) (B : Space k →ₗ[Bit] Lab ch.r) (z : Space k)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "maskBits" => packed ch b L R B z
local notation "modelBits" => model data maskBits
local notation "bound" => ((ch.d + 1) * ch.r)
local notation "A" => (fun i : Fin ch.d => (LinearMap.id : Space k →ₗ[Bit] Space k) + LinearMap.comp (L i) (R i))
local notation "decoded" => kernel G isAdj ch maskBits

theorem act_packed (valid : k ≤ bound) (a : Fin ch.d) (x : Space k) :
    ChartModelBits.act modelBits a.val (pack x) = pack (A a x) := by
  have width : (labelFuel modelBits.1).length = ch.r := labelFuel_width G isAdj ch
  unfold ChartModelBits.act
  rw [numeric_apply_cast (labelFuel modelBits.1) (pack x) width (packed_length x)]
  dsimp only
  rw [numeric_apply_cast (pack x) (labelFuel modelBits.1) (packed_length x) width]
  rw [matrix_reads (R a) _ (right_fields G isAdj ch b L R B z valid a),
    matrix_reads (L a) _ (left_fields G isAdj ch b L R B z valid a), addPacked]
  rfl

theorem actualAct (valid : k ≤ bound) (a : Fin ch.d) :
    actMap modelBits a.val k = A a := by
  apply DFunLike.ext
  intro x
  apply vectorCode_injective k
  rw [← pack_value, ← pack_value, ← act_correct, act_packed G isAdj ch b L R B z valid]

private theorem fold_step (q : Model) (coeff k : ℕ) (indices : List ℕ) (i : ℕ) :
    foldMap q coeff k (indices ++ [i]) LinearMap.id =
      let part := foldMap q coeff k indices LinearMap.id
      if coeff.testBit i then (actMap q i k).comp part else part := by
  simp only [foldMap, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem bit_selected (v : Bit) : toBool v = true ↔ v ≠ 0 := by
  revert v
  decide

theorem fold_selected (valid : k ≤ bound) (p : Pos ch.d) (indices : List (Fin ch.d)) (x : Space k) :
    foldMap modelBits (vectorCode (b.equivFun p)) k (indices.map Fin.val).reverse LinearMap.id x =
      chosenMap ch A (fun i => b.repr p i) indices x := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, List.reverse_cons, fold_step, chosenMap, List.foldr_cons, encoded_bit]
    have read : b.equivFun p i = b.repr p i := by rw [Module.Basis.equivFun_apply]
    rw [read]
    by_cases v : b.repr p i = 0
    · have no : ¬ toBool (b.repr p i) = true := fun h => (bit_selected _).mp h v
      rw [if_neg no, if_pos v]
      exact ih
    · rw [if_pos ((bit_selected _).mpr v), if_neg v, LinearMap.comp_apply, ih,
        actualAct G isAdj ch b L R B z valid]
      rfl

theorem value_packed (valid : k ≤ bound) (p : Pos ch.d) (x : Space k) :
    profileValue modelBits (vectorCode p) (pack x) = pack (modelProfile ch b A B x p) := by
  have width : (labelFuel modelBits.1).length = ch.r := labelFuel_width G isAdj ch
  have coeff := coefficients_correct G isAdj ch maskBits b (basis_fields G isAdj ch b L R B z) p
  have posWidth : (positionFuel modelBits.1).length = ch.d := position_width G isAdj ch
  rw [profile_correct, profileMap, LinearMap.comp_apply, ← root_correct, posWidth, coeff,
    ← EIGNumericRuntime.finRange_vals ch.d, fold_selected G isAdj ch b L R B z valid]
  unfold ChartModelBits.rootRead
  rw [numeric_apply_cast (labelFuel modelBits.1) _ width (packed_length _),
    matrix_reads B _ (read_fields G isAdj ch b L R B z valid)]
  rfl

theorem kernel_agrees (valid : k ≤ bound) (x : Space k) (y : Space (nkernel modelBits))
    (packs : pack y = pack x) : decoded y = modelProfile ch b A B x := by
  funext p
  apply vectorCode_injective ch.r
  rw [← pack_value, ← pack_value, ← kernel_read, packs,
    value_packed G isAdj ch b L R B z valid]

theorem kernel_range (valid : k ≤ bound) :
    Set.range decoded = Set.range (modelProfile ch b A B) := by
  have width := kernelWidth G isAdj ch b L R B z valid
  ext f
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,packs⟩ := pack_exists (pack y) ((packed_length y).trans width)
    exact ⟨x,(kernel_agrees G isAdj ch b L R B z valid x y packs.symm).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,packs⟩ := pack_exists (pack x) ((packed_length x).trans width.symm)
    exact ⟨y,kernel_agrees G isAdj ch b L R B z valid x y packs⟩

end RSGPaper.ChartEncodedProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.ChartCapture

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartTransporters
open ChartModelBits
open ChartPackedLifts
open ChartPackedSemantics
open ChartEncodedModel
open ChartCheckerCorrect
open ChartKernelModels
open ChartCompleteness
open ChartRoot
open ChartEncodedProfiles
open ChartRootSemantics
open ChartKernelChecks
open ChartLiftFamilies
open ChartTestSemantics
open EIGLinearSystem (pack pack_exists)

theorem capture {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))
    (full : Bool) (connected : G.Connected) (D : Kernel ch) (lift : Pos ch.d → Profiles ch)
    (candidate : Candidate G ch D lift) (rootTest : full = true → RootTest G ch D) (positive : 0 < ch.r) :
    Captures G isAdj ch full D := by
  classical
  obtain ⟨b, directions⟩ := ChartDirections.edge_basis G ch connected
  have rank (i : Fin ch.d) := candidate.directionRank (b i) (b.ne_zero i) (directions i)
  obtain ⟨L,R,B,_,_,_,range⟩ := factor_model ch candidate.laws.invariant b rank
  let k := Module.finrank Bit D
  let A (i : Fin ch.d) : Space k →ₗ[Bit] Space k := LinearMap.id + (L i).comp (R i)
  change Set.range (modelProfile ch b A B) = (D : Set (Profiles ch)) at range
  have witness : ∃ z : Space k, full = true →
      modelProfile ch b A B z 0 = 0 ∧ ∀ v, G.Adj (root ch) v → modelProfile ch b A B z (ch.coord v).1 ≠ 0 := by
    by_cases yes : full = true
    · obtain ⟨f,member,fixed,moved⟩ := rootTest yes
      have inRange : f ∈ Set.range (modelProfile ch b A B) := range.symm ▸ member
      obtain ⟨z,rfl⟩ := inRange
      exact ⟨z,fun _ => ⟨fixed,moved⟩⟩
    · exact ⟨0,fun h => (yes h).elim⟩
  obtain ⟨z,satisfies⟩ := witness
  let mask := packed ch b L R B z
  let q := model (ChartNumericInput.read (chartInstanceWord G isAdj ch)) mask
  have valid : k ≤ (ch.d + 1) * ch.r := candidate.dimension
  refine ⟨mask,cap_fit G isAdj ch b L R B z (Nat.ne_of_gt positive), ?_, ?_, ?_⟩
  · change q.2.2 ≤ maxDim q.1
    rw [show q.2.2 = k from dimension_read G isAdj ch b L R B z valid]
    change k ≤ maxDim (ChartNumericInput.read (chartInstanceWord G isAdj ch))
    exact (rawCap G isAdj ch).symm ▸ valid
  · apply SetLike.coe_injective
    change Set.range (kernel G isAdj ch mask) = _
    exact (kernel_range G isAdj ch b L R B z valid).trans range
  · intro yes
    have width : nkernel q = k := kernelWidth G isAdj ch b L R B z valid
    obtain ⟨y,packs⟩ := pack_exists (pack z) ((ChartModelSemantics.packed_length z).trans width.symm)
    have vector : witnessVector q = pack y := (read_witness G isAdj ch b L R B z valid).trans packs.symm
    apply (rootWitness_correct G isAdj ch mask y vector).mpr
    rw [kernel_agrees G isAdj ch b L R B z valid z y packs]
    exact satisfies yes

end RSGPaper.ChartCapture

end

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartTestSemantics
open RSGPaper.ChartCompleteness RSGPaper.ChartRoot RSGPaper.ChartCheckerCorrect
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (full : Bool) (connected : G.Connected) (D : Kernel ch) (lift : RSGPaper.Pos ch.d → Profiles ch)
    (candidate : Candidate G ch D lift) (rootTest : full = true → RootTest G ch D) (positive : 0 < ch.r) :
    Captures G isAdj ch full D :=
  RSGPaper.ChartCapture.capture G isAdj ch full connected D lift candidate rootTest positive
