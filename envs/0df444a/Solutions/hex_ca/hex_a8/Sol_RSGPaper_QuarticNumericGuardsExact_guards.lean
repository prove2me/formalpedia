-- Prove2me | solution 1 for RSGPaper.QuarticNumericGuardsExact.guards
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:27:31.688369+00:00
-- url     : https://prove2.me/submissions/56553c14-e0f1-46f4-9fd4-b6296ffcf659

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_60.hex_62.Thm_RSGPaper_QuarticNumericGuardsExact_matched_guards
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
import Mathlib.Data.Finset.Card
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel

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

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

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

open VIGSATParser (Clauses list_all_poly)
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

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vectorCode_add {s : ℕ} (u v : Fin s → ZMod 2) :
    vectorCode (u + v) = (vectorCode u ^^^ vectorCode v) := by
  rw [vectorCode, vectorCode, vectorCode, ← EIGNumericBits.number_xor]
  apply congrArg (EIGBinaryAddress.number s)
  funext j
  have xor : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact xor _ _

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

end RSGPaper.MatrixBits

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticClauseBit

open RSGRecognition
open BooleanMonomials
open CubicGauge

variable {k : ℕ}

def keep (g : Fin k → Fin 4) (side : Fin 4) (x : Cube k) : Cube k :=
  fun i => if g i = side then x i else 0

theorem add_omit (g : Fin k → Fin 4) (side : Fin 4) (x : Cube k) :
    x + excludeGroup g side x = keep g side x := by
  funext i
  have twice : ∀ b : Bit, b+b=0 := by decide
  by_cases h : g i = side <;> simp [keep,excludeGroup,h,twice]

end RSGPaper.QuarticClauseBit

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNativeSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates

theorem dot_split (n m : ℕ) (x y : Cube (n+m)) :
    CubicGauge.dot x y = CubicGauge.dot ((splitCube n m) x).1 ((splitCube n m) y).1 +
      CubicGauge.dot ((splitCube n m) x).2 ((splitCube n m) y).2 := by
  unfold CubicGauge.dot
  exact Fin.sum_univ_add (fun j => x j*y j)

theorem dot_blocks (data : ℕ) (x y : Cube (nativeWidth data)) :
    CubicGauge.dot x y = CubicGauge.dot (blocks data x).1 (blocks data y).1 +
      (CubicGauge.dot (blocks data x).2.1 (blocks data y).2.1 +
        CubicGauge.dot (blocks data x).2.2 (blocks data y).2.2) := by
  rw [dot_split (width data) (width data+width data),dot_split (width data) (width data)]
  rfl

end RSGPaper.QuarticNativeSecond

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

end RSGPaper.QuarticMask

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

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticCompilerSizes

open RSGRecognition
open EIGNumericRuntime
open QuarticSATWidth
open QuarticPaddingPipeline
open QuarticChannelLayout
open QuarticGraphSize
open QuarticCanonicalProfiles
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

theorem cap_eq (fuel : Word) {k : ℕ} (enough : k ≤ fuel.length) : cap fuel k = 2^k := by
  rw [cap,powerOfTwo_value,List.length_take,Nat.min_eq_left enough]

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticGuardQuadraticEntries

open QuarticGuardEntries
open QuarticGuardTable
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticFirstGuardRows (Output unitDirections)

variable {side : ℕ}
variable (clauses : List (Clause side)) (j : Channel) (copy : Bool)

theorem unitPolarBit_read (axis : Axis side) (i : Output (firstWidth side)) :
    unitPolarBit axis i =
      (nativePositions side).all (fun y => decide (QuarticFirstGuardRows.row (firstWidth side) i
        (QuarticFirstPolar.polar axis.val y) = 0)) := rfl

end RSGPaper.QuarticGuardQuadraticEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericField

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

def pack {d : ℕ} (x : QuarticBinaryField.Word d) : ℕ := EIGBinaryAddress.number d x

theorem pack_list {n : ℕ} (x : QuarticBinaryField.Word n) :
    OAI.MetricKMedian.Binary.Word.value (List.ofFn x) = pack x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,OAI.MetricKMedian.Binary.Word.value_cons,ih]; rfl

theorem index_map {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  rw [← finRange_vals,List.map_map]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

attribute [local irreducible] product monic

end RSGPaper.QuarticNumericField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticNumericLayout

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticChannelLayout
open BooleanMonomials
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

theorem splice_correct (fuel : Word) {n m : ℕ} (enough : n ≤ fuel.length) (lo : Cube n) (hi : Cube m) :
    splice fuel n (vectorCode lo) (vectorCode hi) = vectorCode ((splitCube n m).symm (lo,hi)) := by
  rw [splice,cap_eq _ enough]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow_mul_add _ (vectorCode_lt lo)]
  by_cases lower : k < n
  · have total : k < n+m := by omega
    have right := number_testBit (n+m) (fun i => decide (((splitCube n m).symm (lo,hi)) i = 1)) ⟨k,total⟩
    have left := number_testBit n (fun i => decide (lo i = 1)) ⟨k,lower⟩
    change (vectorCode ((splitCube n m).symm (lo,hi))).testBit k = _ at right
    change (vectorCode lo).testBit k = _ at left
    rw [right,left,if_pos lower]
    have fin : (⟨k,total⟩ : Fin (n+m)) = (⟨k,lower⟩ : Fin n).castAdd m := rfl
    have value := congrArg (fun pair : Cube n × Cube m => pair.1 ⟨k,lower⟩)
      ((splitCube n m).apply_symm_apply (lo,hi))
    change ((splitCube n m).symm (lo,hi)) ((⟨k,lower⟩ : Fin n).castAdd m) = _ at value
    rw [fin,value]
  · rw [if_neg lower]
    by_cases total : k < n+m
    · have upper : k-n < m := by omega
      have right := number_testBit (n+m) (fun i => decide (((splitCube n m).symm (lo,hi)) i = 1)) ⟨k,total⟩
      have left := number_testBit m (fun i => decide (hi i = 1)) ⟨k-n,upper⟩
      change (vectorCode ((splitCube n m).symm (lo,hi))).testBit k = _ at right
      change (vectorCode hi).testBit (k-n) = _ at left
      rw [right,left]
      have fin : (⟨k,total⟩ : Fin (n+m)) = (⟨k-n,upper⟩ : Fin m).natAdd n := by apply Fin.ext; simp; omega
      have value := congrArg (fun pair : Cube n × Cube m => pair.2 ⟨k-n,upper⟩)
        ((splitCube n m).apply_symm_apply (lo,hi))
      change ((splitCube n m).symm (lo,hi)) ((⟨k-n,upper⟩ : Fin m).natAdd n) = _ at value
      rw [fin,value]
    · have first : vectorCode hi < 2^(k-n) :=
        (vectorCode_lt hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have other : vectorCode ((splitCube n m).symm (lo,hi)) < 2^k :=
        (vectorCode_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow first,Nat.testBit_lt_two_pow other]

theorem slice_low (fuel : Word) {n m : ℕ} (enough : n ≤ fuel.length) (v : Cube (n+m)) :
    slice fuel 0 n (vectorCode v) = vectorCode ((splitCube n m v).1) := by
  let p := splitCube n m v
  have exactCode := splice_correct fuel enough p.1 p.2
  rw [show (splitCube n m).symm (p.1,p.2) = v from (splitCube n m).symm_apply_apply v] at exactCode
  rw [← exactCode,splice,slice,cap_eq _ (Nat.zero_le _),pow_zero,Nat.div_one,cap_eq _ enough]
  have h := vectorCode_lt p.1
  simp [Nat.add_mod,Nat.mod_eq_of_lt h]
  rfl

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticNumericDataCorrect

open QuarticNumericData
open QuarticChannelLayout
open QuarticFiniteIndex

theorem index_core {side : ℕ} (g : Group) (i : Fin (side+1)) :
    (dataIndex side (.inl (g,i))).val = core side g.val i.val := by
  change i.val+(side+1)*g.val = g.val*(side+1)+i.val
  ring

theorem index_selector {side : ℕ} (p : Pair) :
    (dataIndex side (QuarticChannelLayout.selector p)).val = QuarticNumericData.selector side (pairIndex p).val := by
  change 4*(side+1)+(pairIndex p).val = _
  rfl

theorem index_aux {side : ℕ} (p : Pair) (b : Bool) (i : Fin (side+1)) :
    (dataIndex side (auxiliary p b i)).val = aux side (pairIndex p).val b.toNat i.val := by
  cases b
  · change 4*(side+1)+(6+(i.val+(side+1)*0+2*(side+1)*(pairIndex p).val)) = _
    unfold aux
    simp [Bool.toNat] <;> ring
  · change 4*(side+1)+(6+(i.val+(side+1)*1+2*(side+1)*(pairIndex p).val)) = _
    unfold aux
    simp [Bool.toNat] <;> ring

theorem first_read (p : Pair) : firstGroup (pairIndex p).val = p.val.1.val := by revert p; decide

theorem second_read (p : Pair) : secondGroup (pairIndex p).val = p.val.2.val := by revert p; decide

private theorem core_small {side : ℕ} (g : Group) (i : Fin (side+1)) : core side g.val i.val < 4*(side+1) := by
  have lower : g.val+1 ≤ 4 := g.isLt
  have upper := Nat.mul_le_mul_right (side+1) lower
  rw [Nat.add_mul,one_mul] at upper
  unfold core
  omega

theorem group_read {side : ℕ} (i : DataIndex side) :
    group side (dataIndex side i).val = (dataGroup i).val := by
  rcases i with ⟨g,i⟩ | p | ⟨p,b,i⟩
  · rw [index_core]
    unfold group
    dsimp only
    rw [if_pos (core_small g i),core,Nat.mul_comm g.val,Nat.mul_add_div (Nat.succ_pos side),Nat.div_eq_of_lt i.isLt,add_zero]
    rfl
  · change group side (dataIndex side (QuarticChannelLayout.selector p)).val = p.val.1.val
    rw [index_selector]
    unfold group QuarticNumericData.selector
    dsimp only
    have inside : 4*(side+1)+(pairIndex p).val < 4*(side+1)+6 := by have := (pairIndex p).isLt; omega
    rw [if_neg (by omega),if_pos inside,Nat.add_sub_cancel_left,first_read]
  · change group side (dataIndex side (auxiliary p b i)).val = p.val.2.val
    rw [index_aux]
    unfold group aux
    dsimp only
    rw [if_neg (by omega),if_neg (by omega),Nat.add_assoc (4*(side+1)+6),
      Nat.add_sub_cancel_left,Nat.mul_comm (2*(pairIndex p).val+b.toNat),Nat.mul_add_div (Nat.succ_pos side),Nat.div_eq_of_lt i.isLt,add_zero]
    have read : (2*(pairIndex p).val+b.toNat)/2 = (pairIndex p).val := by cases b <;> simp [Bool.toNat] <;> omega
    rw [read,second_read]

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open BooleanMonomials

theorem group_coord (side : ℕ) (i : Fin (dataWidth side)) :
    group side i.val = (QuarticLiteralDirection.group side i).val := by
  let j := (dataIndex side).symm i
  have indexEq : dataIndex side j=i := (dataIndex side).apply_symm_apply i
  have read := group_read j
  rw [indexEq] at read
  simpa [QuarticLiteralDirection.group,QuarticSliceCoefficients.index,j] using read

theorem exclude_correct (fuel : Word) {side : ℕ} (room : dataWidth side ≤ fuel.length)
    (selected : Group) (x : QuarticLiteralDirection.Data side) :
    exclude fuel side selected.val (vectorCode x) =
      vectorCode (QuarticClauseBit.excludeGroup (QuarticLiteralDirection.group side) selected x) := by
  have len : (widthTokens fuel side).length = dataWidth side := by simp [widthTokens,coreWidth,List.length_take,Nat.min_eq_left room]
  unfold exclude QuarticNumericField.indices
  rw [len,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  congr 1
  funext i
  unfold excludeBit QuarticClauseBit.excludeGroup
  rw [group_coord]
  have bit := EIGNumericBits.number_testBit (dataWidth side) (fun j => decide (x j=1)) i
  rw [bit]
  by_cases same : QuarticLiteralDirection.group side i=selected
  · simp [same]
  · have different : (QuarticLiteralDirection.group side i).val ≠ selected.val := fun q => same (Fin.ext q)
    simp [same,different]

end RSGPaper.QuarticNumericDataCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticNumericCoordinates

open RSGRecognition
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticEffectiveChart
open ChartNumericInput
open EIGRawCoefficients
open EIGSiteChecks

theorem codeBit {n : ℕ} (v : Pos n) (i : Fin n) :
    (vectorCode v).testBit i.val = toBool (v i) := EIGNumericBits.number_testBit n (fun j => toBool (v j)) i

theorem codeBit_out {n : ℕ} (v : Pos n) {k : ℕ} (outside : n ≤ k) :
    (vectorCode v).testBit k = false :=
  Nat.testBit_lt_two_pow ((vectorCode_lt v).trans_le (Nat.pow_le_pow_right (by decide) outside))

theorem sliceBit (fuel : Word) {start n : ℕ} (hStart : start ≤ fuel.length) (hWidth : n ≤ fuel.length)
    (x : ℕ) (i : Fin n) :
    (slice fuel start n x).testBit i.val = x.testBit (start+i.val) := by
  rw [slice,cap_eq fuel hStart,cap_eq fuel hWidth,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [i.isLt,Nat.add_comm]

theorem xorRange {n : ℕ} (bits : ℕ → Bool) (terms : Fin n → Bit)
    (point : ∀ i : Fin n, fromBool (bits i.val) = terms i) :
    xorSum ((List.range n).map bits) = toBool (∑ i, terms i) := by
  unfold xorSum
  rw [xorFold_bits,fromBool_false,zero_add,MatrixBits.ofFn_map_range,List.map_ofFn,List.sum_ofFn]
  exact congrArg toBool (Finset.sum_congr rfl (fun i _ => point i))

theorem dot_correct (w : Word) {n : ℕ} (size : w.length=n) (v z : Pos n) :
    QuarticNumericPalette.dot w (vectorCode v) (vectorCode z) = toBool (∑ i, v i*z i) := by
  unfold QuarticNumericPalette.dot
  rw [size]
  apply xorRange
  intro i
  rw [codeBit,codeBit,← toBool_and,fromBool_toBool]

theorem slice_prefix (fuel : Word) {n m : ℕ} (room : m ≤ fuel.length)
    (a : Pos n) (b : Pos m) (range : m ≤ n)
    (reads : ∀ j : Fin m, b j = a (Fin.castLE range j)) :
    slice fuel 0 m (vectorCode a) = vectorCode b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < m
  · let i : Fin m := ⟨j,h⟩
    have first := sliceBit fuel (start := 0) (Nat.zero_le _) room (vectorCode a) i
    rw [Nat.zero_add,show i.val=(Fin.castLE range i).val from rfl,codeBit a (Fin.castLE range i)] at first
    exact first.trans (by rw [codeBit b i,reads])
  · have small : slice fuel 0 m (vectorCode a) < 2^m := by
      unfold slice
      rw [cap_eq _ room]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))),
      codeBit_out b (Nat.le_of_not_gt h)]

theorem prefix_padded {n m : ℕ} (a : Pos n) (b : Pos m) (range : m ≤ n)
    (reads : ∀ j : Fin n, a j = if h : j.val < m then b ⟨j.val,h⟩ else 0) :
    vectorCode a = vectorCode b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < m
  · have large : j < n := small.trans_le range
    rw [show (vectorCode a).testBit j = toBool (a ⟨j,large⟩) from codeBit a ⟨j,large⟩,
      show (vectorCode b).testBit j = toBool (b ⟨j,small⟩) from codeBit b ⟨j,small⟩,reads,dif_pos small]
  · by_cases h : j < n
    · rw [show (vectorCode a).testBit j = toBool (a ⟨j,h⟩) from codeBit a ⟨j,h⟩,reads,
        dif_neg small,codeBit_out b (Nat.le_of_not_gt small)]
      rfl
    · rw [codeBit_out a (Nat.le_of_not_gt h),codeBit_out b (Nat.le_of_not_gt small)]

end RSGPaper.QuarticNumericCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericNativeCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticChannelLayout
open QuarticCompilerSizes
open QuarticCanonicalProfiles

theorem field_width (side : ℕ) : fieldSize side = fieldWidth (dataWidth side) := by
  unfold fieldSize fieldWidth QuarticNumericData.coreWidth
  omega

theorem native_width (side : ℕ) : nativeSize side = firstWidth side := by
  unfold nativeSize firstWidth nativeWidth
  rw [field_width]
  omega

theorem position_width (side : ℕ) : positionSize side = posWidth side := by
  unfold positionSize posWidth positionWidth
  rw [native_width]
  omega

theorem one_code (bit : Bit) : vectorCode (oneCube.symm bit) = (EIGSiteChecks.toBool bit).toNat := by
  revert bit
  decide

theorem native_fit (x : Config) (room : Room x) : firstWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ room
  unfold posWidth positionWidth
  omega

theorem data_fit (x : Config) (room : Room x) : dataWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ (native_fit x room)
  unfold firstWidth nativeWidth fieldWidth
  omega

theorem assemble_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    assemble x (vectorCode p.1) (vectorCode p.2.1) (EIGSiteChecks.toBool p.2.2) = nativeCode x.2.1 p := by
  let n := firstWidth x.2.1
  unfold assemble nativeCode
  rw [native_width,← one_code p.2.2]
  rw [splice_correct _ (native_fit x room),splice_correct _ (native_fit x room)]
  rfl

theorem lower_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    lower x (nativeCode x.2.1 p) = vectorCode p.1 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  rw [lower,native_width]
  change slice x.1 0 n (vectorCode ((splitCube n (n+1)).symm (p.1,a))) = _
  have h := slice_low x.1 (n := n) (m := n+1) (native_fit x room) ((splitCube n (n+1)).symm (p.1,a))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem upper_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    upper x (nativeCode x.2.1 p) = vectorCode p.2.1 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  have fit : n ≤ x.1.length := native_fit x room
  have q : nativeCode x.2.1 p = 2^n*vectorCode a+vectorCode p.1 := by
    change vectorCode ((splitCube n (n+1)).symm (p.1,a)) = _
    have h := splice_correct x.1 fit p.1 a
    rw [splice,cap_eq _ fit] at h
    exact h.symm
  have quotient : (nativeCode x.2.1 p) / cap x.1 n = vectorCode a := by
    rw [q,cap_eq _ fit,Nat.mul_add_div (Nat.two_pow_pos n),Nat.div_eq_of_lt (vectorCode_lt p.1),add_zero]
  rw [upper,native_width,slice]
  change (nativeCode x.2.1 p / cap x.1 n) % cap x.1 n = _
  rw [quotient]
  have low := slice_low x.1 (m := 1) fit a
  unfold slice at low
  rw [cap_eq _ (Nat.zero_le _),pow_zero,Nat.div_one] at low
  rw [low,show (splitCube n 1) a = (p.2.1,oneCube.symm p.2.2) from LinearEquiv.apply_symm_apply _ _]

theorem high_exact (x : Config) (p : QuarticLiteralDirection.Position x.2.1) :
    high x (nativeCode x.2.1 p) = EIGSiteChecks.toBool p.2.2 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  let pBits : Cube (n+(n+1)) := (splitCube n (n+1)).symm (p.1,a)
  let i := (Fin.natAdd n ((0 : Fin 1).natAdd n))
  have idx : i.val = 2*n := by simp [i]; omega
  rw [high,native_width]
  change (vectorCode pBits).testBit (2*n) = _
  have h := codeBit pBits i
  rw [idx] at h
  rw [h]
  have outer := congrArg (fun as : Cube n × Cube (n+1) => as.2 ((0 : Fin 1).natAdd n))
    ((splitCube n (n+1)).apply_symm_apply (p.1,a))
  have inner := congrArg (fun as : Cube n × Cube 1 => as.2 0)
    ((splitCube n 1).apply_symm_apply (p.2.1,oneCube.symm p.2.2))
  change pBits i = a ((0 : Fin 1).natAdd n) at outer
  change a ((0 : Fin 1).natAdd n) = p.2.2 at inner
  rw [outer,inner]
theorem dot_native (x : Config) (room : Room x) (a b : QuarticLiteralDirection.U x.2.1) :
    dotNative x (vectorCode a) (vectorCode b) = EIGSiteChecks.toBool (CubicGauge.dot a b) := by
  unfold dotNative
  exact dot_correct _ (by rw [nativeTokens,native_width,List.length_take,Nat.min_eq_left (native_fit x room)]) a b

theorem unit_exact (x : Config) {n : ℕ} (fit : n ≤ x.1.length) (i : Fin n) :
    unit x i.val = vectorCode (EIGLinearSystem.basis i) := by
  rw [unit,cap_eq _ (i.isLt.le.trans fit)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow]
  by_cases inside : k < n
  · rw [show (vectorCode (EIGLinearSystem.basis i)).testBit k =
      EIGSiteChecks.toBool (EIGLinearSystem.basis i ⟨k,inside⟩) from codeBit _ ⟨k,inside⟩]
    by_cases eq : i.val=k
    · have same : i = (⟨k,inside⟩ : Fin n) := Fin.ext eq
      subst i
      simp [EIGLinearSystem.basis,EIGSiteChecks.toBool]
    · have ne : (⟨k,inside⟩ : Fin n) ≠ i := fun same => eq (congrArg Fin.val same.symm)
      simp [eq,EIGLinearSystem.basis,Pi.single_eq_of_ne ne,EIGSiteChecks.toBool]
  · have eq : i.val ≠ k := fun e => inside (e ▸ i.isLt)
    rw [decide_eq_false eq,codeBit_out _ (Nat.le_of_not_gt inside)]

theorem data_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    dataPart x (nativeCode x.2.1 p) = vectorCode (QuarticProjectedData.read x.2.1 p) := by
  unfold dataPart nativeCode QuarticNumericData.coreWidth
  apply slice_prefix _ (data_fit x room) _ _ (by unfold positionWidth firstWidth nativeWidth fieldWidth; omega)
  intro j
  rw [QuarticProjectedData.read_at]
  have eq := congrArg Prod.fst ((positionEquiv (firstWidth x.2.1)).apply_symm_apply p)
  change (splitCube (firstWidth x.2.1) (firstWidth x.2.1+1)
    ((positionEquiv (firstWidth x.2.1)).symm p)).1 = p.1 at eq
  have atJ := congrFun eq ((layout x.2.1).dataInput j)
  exact atJ.symm

theorem native_low (x : Config) (room : Room x) (u : QuarticLiteralDirection.U x.2.1) :
    nativeCode x.2.1 (u,0,0) = vectorCode u := by
  have packing := assemble_exact x room ((u,0,0) : QuarticLiteralDirection.Position x.2.1)
  change assemble x (vectorCode u) (vectorCode (0 : QuarticLiteralDirection.U x.2.1)) false = _ at packing
  rw [← packing,vectorCode_zero,assemble]
  simp [splice]

theorem data_u (x : Config) (room : Room x) (u : QuarticLiteralDirection.U x.2.1) :
    dataPart x (vectorCode u) = vectorCode (QuarticProjectedData.read x.2.1 (u,0,0)) := by
  rw [← native_low x room u]
  exact data_exact x room (u,0,0)

theorem mask_exact (x : Config) (room : Room x) (u : QuarticLiteralDirection.U x.2.1) :
    masked x (vectorCode u) = vectorCode (QuarticLiteralDirection.mask x.2.1 u) := by
  let s := x.2.1
  let low := QuarticProjectedData.read s (u,0,0)
  change (dataPart x (vectorCode u) ^^^ QuarticNumericData.exclude x.1 s 0 (dataPart x (vectorCode u))) = _
  rw [data_u x room]
  have exclude := QuarticNumericDataCorrect.exclude_correct x.1 (data_fit x room) (0 : Group) low
  change QuarticNumericData.exclude x.1 s 0 (vectorCode low) = _ at exclude
  change (vectorCode low ^^^ QuarticNumericData.exclude x.1 s 0 (vectorCode low)) = _
  rw [exclude,← vectorCode_add,QuarticClauseBit.add_omit]
  symm
  apply prefix_padded (range := by change dataWidth x.2.1 ≤ firstWidth x.2.1; unfold firstWidth nativeWidth fieldWidth; omega)
  intro i
  rw [QuarticLiteralDirection.mask,QuarticMask.project_read,QuarticLiteralDirection.keepFirst]
  by_cases h : i.val < dataWidth s
  · rw [dif_pos h,dif_pos h]
    simp only [QuarticClauseBit.keep,decide_eq_true_eq]
    have idx : (layout s).dataInput (⟨i.val,h⟩ : Fin (dataWidth s)) = i := Fin.ext rfl
    unfold low
    rw [QuarticProjectedData.read_at,idx]
  · rw [dif_neg h,dif_neg h]
    rfl

private theorem select_exact {n : ℕ} (h : Bit) (u : Cube n) :
    select (EIGSiteChecks.toBool h) (vectorCode u) = vectorCode (h•u) := by
  have range : ∀ b : Bit, b=0 ∨ b=1 := by decide
  rcases range h with rfl|rfl <;> simp [select,EIGSiteChecks.toBool,vectorCode_zero]

theorem first_profile_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    firstProfile x (nativeCode x.2.1 p) = nativeCode x.2.1 (QuarticLiteralDirection.firstProfile x.2.1 p) := by
  unfold firstProfile
  simp only [lower_exact x room,upper_exact x room,high_exact,dot_native x room]
  unfold profilePart
  rw [select_exact,select_exact,mask_exact x room,mask_exact x room,← vectorCode_add,← vectorCode_add]
  let model : QuarticLiteralDirection.Position x.2.1 :=
    (p.2.2 • p.2.1 + QuarticLiteralDirection.mask x.2.1 p.2.1,
      p.2.2 • p.1 + QuarticLiteralDirection.mask x.2.1 p.1,CubicGauge.dot p.1 p.2.1)
  refine (assemble_exact x room model).trans ?_
  apply congrArg (nativeCode x.2.1)
  change model = (model.1,model.2.1,model.2.2+0)
  rw [add_zero]

theorem polar_exact (x : Config) (room : Room x) (p q : QuarticLiteralDirection.Position x.2.1) :
    polar x (nativeCode x.2.1 p) (nativeCode x.2.1 q) = nativeCode x.2.1 (QuarticFirstPolar.polar p q) := by
  unfold polar
  simp only [high_exact,lower_exact x room,upper_exact x room,select_exact,
    ← vectorCode_add,dot_native x room,← EIGLinearSystem.toBool_add]
  exact assemble_exact x room (QuarticFirstPolar.polar p q)
end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericLocalForms

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericNativeCorrect
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericCoordinates
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticLiteralDirection (Data Position)

theorem position_fit (x : Config) (room : LabFits x) : Room x := by
  change dataWidth x.2.1+(posWidth x.2.1+posWidth x.2.1) ≤ x.1.length at room
  change posWidth x.2.1 ≤ x.1.length
  omega

theorem label_splice (x : Config) (fit : LabFits x)
    (u : Data x.2.1) (v w : Position x.2.1) :
    vectorCode (labelCube x.2.1 (u,v,w)) =
      splice x.1 (dataWidth x.2.1) (vectorCode u)
        (splice x.1 (posWidth x.2.1) (nativeCode x.2.1 v) (nativeCode x.2.1 w)) := by
  let n := posWidth x.2.1
  let lo : Cube n := (positionEquiv (firstWidth x.2.1)).symm v
  let hi : Cube n := (positionEquiv (firstWidth x.2.1)).symm w
  let tail := (splitCube n n).symm (lo,hi)
  have inner := splice_correct x.1 (position_fit x fit) lo hi
  have outer := splice_correct x.1 (data_fit x (position_fit x fit)) u tail
  calc
    vectorCode (labelCube x.2.1 (u,v,w)) = vectorCode ((splitCube (dataWidth x.2.1) (n+n)).symm (u,tail)) := rfl
    _ = splice x.1 (dataWidth x.2.1) (vectorCode u) (vectorCode tail) := outer.symm
    _ = _ := congrArg (splice x.1 (dataWidth x.2.1) (vectorCode u)) inner.symm

theorem first_mask_exact (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    firstMask x (nativeCode x.2.1 p) = vectorCode (labelCube x.2.1 (0,p,0)) := by
  have zero : nativeCode x.2.1 (0 : Position x.2.1) = 0 := by simp [nativeCode,vectorCode_zero]
  rw [label_splice x fit,vectorCode_zero,zero,firstMask]
  simp [splice,QuarticNumericData.coreWidth]

theorem second_mask_exact (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    secondMask x (nativeCode x.2.1 p) = vectorCode (labelCube x.2.1 (0,0,p)) := by
  have dataRoom := data_fit x (position_fit x fit)
  have posRoom := position_fit x fit
  have combined : dataWidth x.2.1+posWidth x.2.1 ≤ x.1.length := by
    change dataWidth x.2.1+(posWidth x.2.1+posWidth x.2.1) ≤ x.1.length at fit
    omega
  have zero : nativeCode x.2.1 (0 : Position x.2.1) = 0 := by simp [nativeCode,vectorCode_zero]
  rw [label_splice x fit,vectorCode_zero,zero,secondMask,position_width]
  unfold QuarticNumericData.coreWidth splice
  simp only [cap_eq _ dataRoom,cap_eq _ posRoom,cap_eq _ combined,add_zero,pow_add,mul_assoc]

theorem native_dot (side : ℕ) (p q : Position side) :
    CubicGauge.dot ((positionEquiv (firstWidth side)).symm p) ((positionEquiv (firstWidth side)).symm q) =
      QuarticFirstPolar.pairing p q := by
  let n := firstWidth side
  let E := positionEquiv n
  change CubicGauge.dot (E.symm p) (E.symm q) = _
  refine (QuarticNativeSecond.dot_split n (n+1) (E.symm p) (E.symm q)).trans ?_
  have first (a : Position side) :
      (splitCube n (n+1)) (E.symm a) = (a.1,(splitCube n 1).symm (a.2.1,oneCube.symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n 1,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp [QuarticFirstPolar.pairing,CubicGauge.dot,oneCube,add_assoc]
  rfl

theorem label_dot (side : ℕ) (p q : Label side) :
    CubicGauge.dot (labelCube side p) (labelCube side q) =
      CubicGauge.dot p.1 q.1 + (QuarticFirstPolar.pairing p.2.1 q.2.1 + QuarticFirstPolar.pairing p.2.2 q.2.2) := by
  let d := dataWidth side
  let n := posWidth side
  have first (a : Label side) :
      (splitCube d (n+n)) (labelCube side a) =
        (a.1,(splitCube n n).symm
          ((positionEquiv (firstWidth side)).symm a.2.1,(positionEquiv (firstWidth side)).symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  change CubicGauge.dot (labelCube side p) (labelCube side q) = _
  refine (QuarticNativeSecond.dot_split d (n+n) (labelCube side p) (labelCube side q)).trans ?_
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n n,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,native_dot,native_dot]

theorem first_form (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    Coefficients x.2.1 (firstMask x (nativeCode x.2.1 p)) (firstRow (QuarticPrimaryLayout.pairingRow p)) := by
  refine ⟨(0,p,0),first_mask_exact x fit p,?_⟩
  intro y
  rw [label_dot]
  simp only [Prod.fst,Prod.snd]
  have swap : QuarticFirstPolar.pairing y.2.1 p = QuarticFirstPolar.pairing p y.2.1 := by
    simp [QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm]
  change _ = QuarticFirstPolar.pairing p y.2.1
  simp [CubicGauge.dot,QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm] at swap ⊢

theorem second_form (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    Coefficients x.2.1 (secondMask x (nativeCode x.2.1 p)) (secondRow (QuarticPrimaryLayout.pairingRow p)) := by
  refine ⟨(0,0,p),second_mask_exact x fit p,?_⟩
  intro y
  rw [label_dot]
  change CubicGauge.dot y.1 0 + (QuarticFirstPolar.pairing y.2.1 0+QuarticFirstPolar.pairing y.2.2 p) =
    QuarticFirstPolar.pairing p y.2.2
  simp [CubicGauge.dot,QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm]

end RSGPaper.QuarticNumericLocalForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace RSGPaper.QuarticNumericEnumerations

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open EIGSiteChecks
open QuarticNumericLocalRows
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericDirections
open QuarticNumericData
open QuarticCompilerSizes
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticVertexNumbers
open QuarticEffectiveLinearForms

theorem position_cube_codes (n : ℕ) :
    (QuarticEffectiveSteps.cubes n).map vectorCode = List.range (2^n) := by
  unfold QuarticEffectiveSteps.cubes
  rw [List.map_ofFn,← finRange_vals,List.finRange,List.map_ofFn]
  exact congrArg List.ofFn (funext bitsAt_correct)

theorem native_points (x : Config) (room : 2^posWidth x.2.1 ≤ x.1.length) :
    points x = (nativePositions x.2.1).map (nativeCode x.2.1) := by
  have fits : posWidth x.2.1 ≤ x.1.length := Nat.lt_two_pow_self.le.trans room
  unfold points nativePositions
  rw [position_width,cap_eq _ fits,boundedRange_eq _ room,List.map_map]
  rw [← position_cube_codes (posWidth x.2.1)]
  apply List.map_congr_left
  intro p _
  change vectorCode p = vectorCode ((layout x.2.1).position.symm ((layout x.2.1).position p))
  rw [LinearEquiv.symm_apply_apply]

theorem position_axes (x : Config) (room : Room x) :
    axisIndices x = (List.finRange (posWidth x.2.1)).map Fin.val := by
  unfold axisIndices tokens
  rw [position_width,List.length_take,Nat.min_eq_left room,finRange_vals]

theorem selected_map {A B C : Type} {P : B → Prop} (items : List A) (f : A → B)
    (test : B → Bool) (tested : ∀ b, test b = true ↔ P b) (emit : (b : B) → P b → C) :
    QuarticGuardEntries.selected (items.map f) test tested emit =
      QuarticGuardEntries.selected items (test ∘ f) (fun a => tested (f a)) (fun a h => emit (f a) h) := by
  unfold QuarticGuardEntries.selected
  rw [List.filterMap_map]
  rfl

theorem selected_pair {A B C D : Type} {P : A → Prop} (items : List A) (code : A → B)
    (test : B → Bool) (checks : ∀ a, test (code a)=true ↔ P a)
    (checked : A → Bool) (checked_ok : ∀ a, checked a=true ↔ P a)
    (raw : B → C) (emit : (i : A) → P i → D) (rel : C → D → Prop)
    (valid : ∀ x h, rel (raw (code x)) (emit x h)) :
    List.Forall₂ rel (((items.map code).filter test).map raw)
      (QuarticGuardEntries.selected items checked checked_ok emit) := by
  unfold QuarticGuardEntries.selected
  induction items with
  | nil => exact .nil
  | cons a items ih =>
    cases h : test (code a)
    · have no : checked a ≠ true := fun yes => by simpa [h] using (checks a).mpr ((checked_ok a).mp yes)
      simp only [List.map_cons,List.filter_cons,List.filterMap_cons,h,if_false,dif_neg no]
      exact ih
    · have ok := (checks a).mp h
      have yes := (checked_ok a).mpr ok
      simp only [List.map_cons,List.filter_cons,List.filterMap_cons,h,if_true,dif_pos yes]
      exact .cons (valid a _) ih

theorem product_codes {A B C D : Type} (xs : List A) (ys : List B) (f : A → C) (g : B → D) :
    ((xs.map f).product (ys.map g)) =
      (QuarticGuardEntries.pairs xs ys).map fun a => (f a.1,g a.2) := by
  unfold List.product QuarticGuardEntries.pairs
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp only [List.map_map,Function.comp_def]

end RSGPaper.QuarticNumericEnumerations

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace RSGPaper.QuarticNumericDirectionsCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticEffectiveDirections
open QuarticCanonicalProfiles
open QuarticNumericField

theorem field_fit (fuel : Word) (side : ℕ) (room : FieldRoom fuel side) :
    fieldSize side ≤ fuel.length := Nat.lt_two_pow_self.le.trans room

theorem join_blocks (fuel : Word) (side : ℕ) (room : FieldRoom fuel side)
    (a b c : Cube (fieldWidth (dataWidth side))) :
    vectorCode ((QuarticNativeSecond.blocks (dataWidth side)).symm (a,b,c)) =
      splice fuel (fieldSize side) (vectorCode a) (splice fuel (fieldSize side) (vectorCode b) (vectorCode c)) := by
  have fit := field_fit fuel side room
  rw [field_width] at fit ⊢
  rw [splice_correct _ fit,splice_correct _ fit]
  rfl

theorem field_twice_fit (fuel : Word) (side : ℕ) (room : FieldRoom fuel side) :
    2*fieldSize side ≤ fuel.length := by
  have powBound (n : ℕ) : 2*n ≤ 2^n := by
    induction n with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k =>
        rw [pow_succ]
        omega
  exact (powBound _).trans room

end RSGPaper.QuarticNumericDirectionsCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2150000

namespace RSGPaper.QuarticNumericAxisCorrect

open RSGRecognition
open BooleanMonomials
open CubicGauge
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCoordinates
open QuarticNumericNative
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticDirectionSpan
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticLiteralDirection (U)

def axis (m : ℕ) : Output m → QuarticDirectionSpan.Position m
  | .u i => uAxis i
  | .v i => vAxis i
  | .w => wAxis m

def ord (m : ℕ) : Output m → ℕ
  | .u i => i.val
  | .v i => m+i.val
  | .w => 2*m

theorem row_as_pair (m : ℕ) (o : Output m) (p : QuarticDirectionSpan.Position m) :
    row m o p = QuarticFirstPolar.pairing (axis m o) p := by
  rcases o with i|i|_
  · change p.1 i = CubicGauge.dot (e i) p.1+CubicGauge.dot 0 p.2.1+0*p.2.2
    rw [QuarticDataTensor.dot_basis]
    simp [CubicGauge.dot]
  · change p.2.1 i = CubicGauge.dot 0 p.1+CubicGauge.dot (e i) p.2.1+0*p.2.2
    rw [QuarticDataTensor.dot_basis]
    simp [CubicGauge.dot]
  · change p.2.2 = CubicGauge.dot 0 p.1+CubicGauge.dot 0 p.2.1+1*p.2.2
    simp [CubicGauge.dot]

theorem unit_as_power (x : Config) {n : ℕ} (room : n ≤ x.1.length) (i : Fin n) :
    vectorCode (e i) = 2^i.val := by
  have same : e i = EIGLinearSystem.basis i := by
    funext k
    by_cases h : k=i
    · simp [e,indicator,EIGLinearSystem.basis,h]
    · simp [e,indicator,EIGLinearSystem.basis,h,Pi.single_eq_of_ne h]
  rw [same,← unit_exact x room,unit,cap_eq _ (i.isLt.le.trans room)]

theorem axis_code (x : Config) (room : Room x) (o : Output (firstWidth x.2.1)) :
    nativeCode x.2.1 (axis _ o) = unit x (ord _ o) := by
  let m := firstWidth x.2.1
  have fit : m ≤ x.1.length := native_fit x room
  have both : 2*m ≤ x.1.length := by
    change positionWidth m ≤ x.1.length at room
    unfold positionWidth at room
    omega
  rcases o with i|i|_
  · change nativeCode x.2.1 (e i,0,0) = cap x.1 i.val
    rw [native_low x room,unit_as_power x fit,cap_eq _ (i.isLt.le.trans fit)]
  · change nativeCode x.2.1 (0,e i,0) = cap x.1 (m+i.val)
    have assembled := assemble_exact x room ((0,e i,0) : QuarticLiteralDirection.Position x.2.1)
    change assemble x (vectorCode (0 : U x.2.1)) (vectorCode (e i)) false = _ at assembled
    rw [← assembled,assemble,native_width,unit_as_power x fit,vectorCode_zero]
    change splice x.1 m 0 (splice x.1 m (2^i.val) 0) = cap x.1 (m+i.val)
    have enough : m+i.val ≤ x.1.length := by have := i.isLt; omega
    simp only [splice,cap_eq _ fit,cap_eq _ enough,mul_zero,zero_add,add_zero,pow_add]
  · change nativeCode x.2.1 (0,0,1) = cap x.1 (2*m)
    have assembled := assemble_exact x room ((0,0,1) : QuarticLiteralDirection.Position x.2.1)
    change assemble x (vectorCode (0 : U x.2.1)) (vectorCode (0 : U x.2.1)) true = _ at assembled
    rw [← assembled,assemble,native_width,vectorCode_zero]
    change splice x.1 m 0 (splice x.1 m 0 1) = cap x.1 (2*m)
    simp only [splice,cap_eq _ fit,cap_eq _ both,mul_one,add_zero]
    change (2:ℕ)^m * 2^m = 2^(2*m)
    exact (pow_add (2:ℕ) m m).symm.trans (congrArg ((2:ℕ)^·) (by omega))

theorem native_bit (s : ℕ) (a : QuarticLiteralDirection.Position s) (o : Output (firstWidth s)) :
    (nativeCode s a).testBit (ord _ o) = EIGSiteChecks.toBool (row _ o a) := by
  let m := firstWidth s
  let E := positionEquiv m
  let lo := splitCube m (m+1)
  let hi := splitCube m 1
  let z := E.symm a
  have zLow : lo z = (a.1,hi.symm (a.2.1,oneCube.symm a.2.2)) := LinearEquiv.apply_symm_apply _ _
  have zHi : hi (lo z).2 = (a.2.1,oneCube.symm a.2.2) := by
    rw [zLow,LinearEquiv.apply_symm_apply]
  rcases o with i|i|_
  · have inside := codeBit z (i.castAdd (m+1))
    exact inside.trans (congrArg (fun x : Cube m × Cube (m+1) => EIGSiteChecks.toBool (x.1 i)) zLow)
  · have inside := codeBit z ((i.castAdd 1).natAdd m)
    exact inside.trans (congrArg (fun x : Cube m × Cube 1 => EIGSiteChecks.toBool (x.1 i)) zHi)
  · have inside := codeBit z (((0 : Fin 1).natAdd m).natAdd m)
    have atI : (((0 : Fin 1).natAdd m).natAdd m).val = 2*m := by simp; omega
    rw [atI] at inside
    exact inside.trans (congrArg (fun x : Cube m × Cube 1 => EIGSiteChecks.toBool (x.2 0)) zHi)

end RSGPaper.QuarticNumericAxisCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2250000

namespace RSGPaper.QuarticNumericClauseRowsCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericCouplers
open QuarticNumericGuards
open QuarticNumericClauseInput
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticEffectiveLinearForms
open QuarticGuardTable
open QuarticNumericSATCorrect
open QuarticGraphSteps (Channel)
open QuarticNumericSAT (RawGuardClause)
open QuarticLiteralDirection (Data Position)

theorem native_position_code (s : ℕ) (p : Pos (posWidth s)) :
    nativeCode s ((layout s).position p) = vectorCode p := by
  unfold nativeCode
  exact congrArg vectorCode ((layout s).position.symm_apply_apply p)

theorem native_row (s : ℕ) (p : Pos (posWidth s)) :
    fromCoefficients (layout s).position.symm p =
      QuarticPrimaryLayout.pairingRow ((layout s).position p) := by
  apply DFunLike.ext
  intro q
  change CubicGauge.dotLinear p ((layout s).position.symm q) = _
  rw [CubicGauge.dotLinear_read]
  exact (congrArg (fun z => CubicGauge.dot z ((layout s).position.symm q))
    ((layout s).position.symm_apply_apply p).symm).trans (native_dot s _ _)

end RSGPaper.QuarticNumericClauseRowsCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericQuadraticRowsCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericLocalRows
open QuarticNumericLocalForms
open QuarticNumericAxisCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericEnumerations
open QuarticNumericLayout
open QuarticNumericCouplers (fromProfile)
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticDirectionSpan
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticGraphSteps (Channel)

variable {x : Config} {cs : List (Clause x.2.1)} {j : Channel} {copy : Bool}

private theorem zero_boolean (b : Bit) : (!EIGSiteChecks.toBool b) = true ↔ b=0 := by
  revert b
  decide

theorem allow_first_unit (x : Config) (fit : Room x) (room : 2^posWidth x.2.1 ≤ x.1.length)
    (a b : Output (firstWidth x.2.1)) :
    firstUnitAllowed x (ord _ a) (ord _ b) = true ↔
      ∀ y, row _ b (QuarticFirstPolar.polar (axis _ a) y) = 0 := by
  have compare (p : QuarticLiteralDirection.Position x.2.1) :
      (!((polar x (unit x (ord _ a)) (nativeCode x.2.1 p)).testBit (ord _ b))) = true ↔
        row _ b (QuarticFirstPolar.polar (axis _ a) p)=0 := by
    rw [← axis_code x fit,polar_exact x fit,native_bit]
    exact zero_boolean _
  unfold firstUnitAllowed
  rw [native_points x room,List.all_eq_true]
  constructor
  · intro all p
    exact (compare p).mp (all _ (List.mem_map_of_mem (QuarticEffectiveLinearForms.mem_nativePositions _ p)))
  · intro all a h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact (compare p).mpr (all p)

theorem first_unit (fit : LabFits x) (a b : Output (firstWidth x.2.1))
    (unitDir : axis _ a ∈ unitDirections (firstWidth x.2.1))
    (allows : ∀ y, row _ b (QuarticFirstPolar.polar (axis _ a) y)=0) :
    EncodesEntry (firstUnit x (ord _ a) (ord _ b))
      (entry (Request.firstUnit (clauses := cs) (channel := j) (copy := copy) (axis _ a) unitDir b allows)) := by
  let room := position_fit x fit
  have left := (axis_code x room a).symm
  have right := (axis_code x room b).symm
  refine ⟨left,?_,?_⟩
  · change Coefficients x.2.1 (firstMask x (unit x (ord _ b))) (firstRow (row _ b))
    rw [right]
    have same : row _ b = QuarticPrimaryLayout.pairingRow (axis _ b) :=
      DFunLike.ext _ _ (row_as_pair _ b)
    rw [same]
    exact first_form x fit _
  · change (firstProfile x (unit x (ord _ a))).testBit (ord _ b) =
       EIGSiteChecks.toBool (row _ b (QuarticLiteralDirection.firstProfile x.2.1 (axis _ a)))
    rw [left,first_profile_exact x room,native_bit]

theorem second_unit (fit : LabFits x) (a : Output (firstWidth x.2.1))
    (p : QuarticLiteralDirection.Position x.2.1)
    (unitDir : axis _ a ∈ unitDirections (firstWidth x.2.1))
    (ann : secondSupport (QuarticPrimaryLayout.pairingRow p)) :
    EncodesEntry (secondUnit x (ord _ a) (nativeCode x.2.1 p))
      (entry (Request.secondUnit (clauses := cs) (channel := j) (copy := copy) (axis _ a) unitDir
        (QuarticPrimaryLayout.pairingRow p) ann)) :=
  ⟨(axis_code x (position_fit x fit) a).symm,second_form x fit p,rfl⟩

end RSGPaper.QuarticNumericQuadraticRowsCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericSecondSupport

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticEffectiveGuardTests
open QuarticLiteralDirection (U Position)

private theorem packed_lower (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (room : Room (config fuel s)) (p : Position s) :
    let b := QuarticNativeSecond.blocks (dataWidth s) p.1
    slice fuel 0 (2*fieldSize s) (nativeCode s p) =
      2^fieldSize s * vectorCode b.2.1 + vectorCode b.1 := by
  let x := config fuel s
  let d := fieldSize s
  let b := QuarticNativeSecond.blocks (dataWidth s) p.1
  have dFits : d ≤ fuel.length := field_fit fuel s field
  have doubleFits : 2*d ≤ fuel.length := field_twice_fit fuel s field
  have nFits : nativeSize s ≤ fuel.length := by
    rw [native_width]
    exact native_fit x room
  have nn : 2*d ≤ nativeSize s := by
    change 2*fieldSize s ≤ nativeSize s
    rw [native_width,field_width]
    unfold firstWidth QuarticChannelLayout.nativeWidth
    omega
  have W : d = fieldWidth (dataWidth s) := field_width s
  have blocks : vectorCode p.1 = splice fuel d (vectorCode b.1) (splice fuel d (vectorCode b.2.1) (vectorCode b.2.2)) := by
    have h := join_blocks fuel s field b.1 b.2.1 b.2.2
    have inv : (QuarticNativeSecond.blocks (dataWidth s)).symm (b.1,b.2.1,b.2.2) = p.1 :=
      (QuarticNativeSecond.blocks (dataWidth s)).symm_apply_apply p.1
    exact (congrArg vectorCode inv).symm.trans h
  have packed := (assemble_exact x room p).symm
  change nativeCode s p =
    splice fuel (nativeSize s) (vectorCode p.1)
      (splice fuel (nativeSize s) (vectorCode p.2.1) (EIGSiteChecks.toBool p.2.2).toNat) at packed
  have loBound : vectorCode b.1 < 2^d := by rw [W]; exact vectorCode_lt _
  have midBound : vectorCode b.2.1 < 2^d := by rw [W]; exact vectorCode_lt _
  have exp : 2^d * 2^d = 2^(2*d) := by rw [show 2*d=d+d by omega,pow_add]
  have small : 2^d * vectorCode b.2.1 + vectorCode b.1 < 2^(2*d) := by
    have scaled := Nat.mul_le_mul_left (2^d) (Nat.succ_le_of_lt midBound)
    rw [Nat.mul_succ,exp] at scaled
    omega
  have divides : 2^(2*d) ∣ 2^nativeSize s := pow_dvd_pow 2 nn
  obtain ⟨k,hk⟩ := divides
  change slice fuel 0 (2*d) (nativeCode s p) = _
  rw [packed,blocks]
  simp only [slice,splice,cap_eq _ (Nat.zero_le _),cap_eq _ dFits,cap_eq _ doubleFits,
    cap_eq _ nFits,pow_zero,Nat.div_one]
  rw [hk]
  have expanded (t : ℕ) :
      2^(2*d)*k*t + (2^d*(2^d*vectorCode b.2.2+vectorCode b.2.1)+vectorCode b.1) =
        2^(2*d)*(k*t+vectorCode b.2.2)+(2^d*vectorCode b.2.1+vectorCode b.1) := by
    rw [← exp]
    ring
  rw [expanded,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]

theorem allowed (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (room : Room (config fuel s)) (p : Position s) :
    secondAllowed (config fuel s) (nativeCode s p) = true ↔
      secondSupport (QuarticPrimaryLayout.pairingRow p) := by
  let b := QuarticNativeSecond.blocks (dataWidth s) p.1
  have reads (u v : Pos (QuarticNativeSecond.width (dataWidth s))) :
      QuarticPrimaryLayout.pairingRow p (QuarticEffectiveGuardTests.lower s u v) =
        CubicGauge.dot b.1 u+CubicGauge.dot b.2.1 v := by
    change CubicGauge.dot p.1 ((QuarticNativeSecond.blocks (dataWidth s)).symm (u,v,0))+
      CubicGauge.dot p.2.1 0+p.2.2*0 = _
    rw [QuarticNativeSecond.dot_blocks,LinearEquiv.apply_symm_apply]
    simp [b,CubicGauge.dot,add_assoc]
  have support : secondSupport (QuarticPrimaryLayout.pairingRow p) ↔ b.1=0 ∧ b.2.1=0 := by
    rw [second_support_iff]
    constructor
    · intro h
      constructor
      · funext i
        have atI := h (e i) 0
        rw [reads,QuarticFirstPolar.dot_swap,QuarticDataTensor.dot_basis] at atI
        simpa [CubicGauge.dot] using atI
      · funext i
        have atI := h 0 (e i)
        rw [reads,QuarticFirstPolar.dot_swap b.2.1,QuarticDataTensor.dot_basis] at atI
        simpa [CubicGauge.dot] using atI
    · rintro ⟨left,right⟩ u v
      rw [reads,left,right]
      simp [CubicGauge.dot]
  have packZero {n : ℕ} (v : Pos n) : vectorCode v=0 ↔ v=0 := by
    rw [← vectorCode_zero n,(vectorCode_injective n).eq_iff]
  unfold secondAllowed
  change decide (slice fuel 0 (2*fieldSize s) (nativeCode s p)=0) = true ↔ _
  rw [decide_eq_true_eq,packed_lower fuel s field room,support]
  constructor
  · intro h
    change 2^fieldSize s * vectorCode b.2.1 + vectorCode b.1=0 at h
    have nz := Nat.two_pow_pos (fieldSize s)
    have low : vectorCode b.1=0 := by omega
    have mid : vectorCode b.2.1=0 := by
      have z : 2^fieldSize s * vectorCode b.2.1=0 := by omega
      exact (Nat.mul_eq_zero.mp z).resolve_left (Nat.ne_of_gt nz)
    exact ⟨(packZero _).mp low,(packZero _).mp mid⟩
  · rintro ⟨left,right⟩
    rw [show (QuarticNativeSecond.blocks (dataWidth s) p.1).1=0 from left,
      show (QuarticNativeSecond.blocks (dataWidth s) p.1).2.1=0 from right]
    simp [vectorCode_zero]

end RSGPaper.QuarticNumericSecondSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNumericQuadraticLists

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGNumericRuntime
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericGuards
open QuarticNumericAxisCorrect
open QuarticNumericQuadraticRowsCorrect
open QuarticNumericClauseRowsCorrect
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticFirstGuardRows
open QuarticGuardQuadraticEntries
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Position)

def typedAxis (s : ℕ) (o : Output (firstWidth s)) :
    {p : Position s // p ∈ unitDirections (firstWidth s)} :=
  ⟨axis _ o,by
    cases o with
    | u i => exact Or.inl (Or.inl ⟨i,rfl⟩)
    | v i => exact Or.inl (Or.inr ⟨i,rfl⟩)
    | w => exact Or.inr (Set.mem_singleton _)⟩

theorem unit_list_axes (s : ℕ) :
    unitEntries s = (outputs (firstWidth s)).map (typedAxis s) := by
  unfold unitEntries outputs
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl

theorem ord_axes (x : Config) (fit : Room x) :
    axisIndices x = (outputs (firstWidth x.2.1)).map (ord (firstWidth x.2.1)) := by
  let n := firstWidth x.2.1
  rw [position_axes x fit,finRange_vals]
  have width : posWidth x.2.1=2*n+1 := by
    change n+(n+1)=2*n+1
    omega
  rw [width,outputs,List.map_append,List.map_append,List.map_map,List.map_map,List.map_cons,List.map_nil]
  change List.range (2*n+1) =
    ((List.finRange n).map Fin.val ++ (List.finRange n).map (fun i => n+i.val))++[2*n]
  have second : (List.finRange n).map (fun i => n+i.val) = (List.range n).map (n+·) := by
    rw [← finRange_vals,List.map_map]
    rfl
  rw [second,finRange_vals,List.range_succ,show 2*n=n+n by omega,List.range_add]

theorem typed_pairs_map {A B C D : Type} (xs : List A) (ys : List B) (f : A → C) (g : B → D) :
    pairs (xs.map f) (ys.map g) = (pairs xs ys).map (fun a => (f a.1,g a.2)) := by
  unfold pairs
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp only [List.map_map,Function.comp_def]

end RSGPaper.QuarticNumericQuadraticLists

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNumericQuadraticLists

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGNumericRuntime
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericGuards
open QuarticNumericAxisCorrect
open QuarticNumericQuadraticRowsCorrect
open QuarticNumericClauseRowsCorrect
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticFirstGuardRows
open QuarticGuardQuadraticEntries
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Position)

variable {x : Config}

attribute [local irreducible] QuarticNumericLocalRows.firstUnitAllowed

theorem first_units (fit : LabFits x) (room : 2^posWidth x.2.1 ≤ x.1.length)
    (cs : List (Clause x.2.1)) (j : Channel) (copy : Bool) :
    List.Forall₂ EncodesEntry (firstUnits x) (QuarticGuardQuadraticEntries.firstUnit cs j copy) := by
  let s := x.2.1
  let n := firstWidth s
  let outputs := QuarticGuardQuadraticEntries.outputs n
  let inputs := pairs outputs outputs
  let pack := fun p : Output n × Output n => (ord n p.1,ord n p.2)
  let typed := fun p : Output n × Output n => (typedAxis s p.1,p.2)
  have left : (axisIndices x).product (axisIndices x) = inputs.map pack := by
    rw [ord_axes x (position_fit x fit),product_codes]
  have right : pairs (unitEntries s) outputs = inputs.map typed := by
    rw [unit_list_axes]
    change pairs (outputs.map (typedAxis s)) outputs =
      (pairs outputs outputs).map (fun a => (typedAxis s a.1,a.2))
    have tied := typed_pairs_map outputs outputs (typedAxis s) id
    simpa only [List.map_id,id_eq] using tied
  unfold firstUnits filterEntries QuarticGuardQuadraticEntries.firstUnit
  dsimp only
  rw [left,right,selected_map]
  let allowed (p : Output n × Output n) : Prop :=
    ∀ y, row n p.2 (QuarticFirstPolar.polar (axis n p.1) y)=0
  let check (p : Output n × Output n) :=
    (nativePositions s).all (fun y => decide (row n p.2 (QuarticFirstPolar.polar (axis n p.1) y)=0))
  have checks (p : Output n × Output n) : check p=true ↔ allowed p := by
    simp only [check,allowed,List.all_eq_true,decide_eq_true_eq]
    exact ⟨fun h y => h y (mem_nativePositions _ y),fun h y _ => h y⟩
  let pred (p : ℕ × ℕ) := firstUnitAllowed x p.1 p.2
  let make (p : ℕ × ℕ) := firstUnit x p.1 p.2
  let named (p : Output n × Output n) (ok : allowed p) : QuarticGuardEntries.Entry cs j copy :=
    entry (Request.firstUnit _ (typedAxis s p.1).property p.2 ok)
  have accepts (p : Output n × Output n) : pred (pack p)=true ↔ allowed p :=
    allow_first_unit x (position_fit x fit) room p.1 p.2
  have emits (p : Output n × Output n) (ok : allowed p) :
      EncodesEntry (make (pack p)) (named p ok) :=
    first_unit fit p.1 p.2 (typedAxis s p.1).property ok
  let rel := @EncodesEntry s cs j copy
  have matched := @selected_pair (Output n × Output n) (ℕ × ℕ) QuarticNumericLocalRows.Entry
    (QuarticGuardEntries.Entry cs j copy) allowed inputs pack pred accepts check checks make named rel emits
  dsimp only [rel,pack,pred,make,check,named,allowed] at matched
  simp only [Function.comp_def,Function.comp_apply,typed,unitPolarBit_read]
  exact matched

end RSGPaper.QuarticNumericQuadraticLists

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNumericQuadraticLists

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGNumericRuntime
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericGuards
open QuarticNumericAxisCorrect
open QuarticNumericQuadraticRowsCorrect
open QuarticNumericClauseRowsCorrect
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticFirstGuardRows
open QuarticGuardQuadraticEntries
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Position)

attribute [local irreducible] QuarticNumericLocalRows.secondAllowed

theorem second_units (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (fit : LabFits (config fuel s))
    (room : 2^posWidth s ≤ fuel.length) (cs : List (Clause s)) (j : Channel) (copy : Bool) :
    List.Forall₂ EncodesEntry (secondUnits (config fuel s)) (QuarticGuardQuadraticEntries.secondUnit cs j copy) := by
  let x := config fuel s
  let n := firstWidth s
  let os := outputs n
  let ps := QuarticEffectiveSteps.cubes (posWidth s)
  let inputs := pairs os ps
  let code := fun p : Output n × Pos (posWidth s) => (ord n p.1,vectorCode p.2)
  let typed := fun p : Output n × Pos (posWidth s) =>
    (typedAxis s p.1, fromCoefficients (layout s).position.symm p.2)
  have native := position_fit x fit
  have pointCodes : points x = ps.map vectorCode := by
    rw [native_points x room]
    unfold nativePositions
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    exact native_position_code s v
  have left : (axisIndices x).product (points x) = inputs.map code := by
    rw [ord_axes x native,pointCodes]
    exact product_codes os ps (ord n) vectorCode
  have right : pairs (unitEntries s) (positionForms s) = inputs.map typed := by
    rw [unit_list_axes]
    unfold positionForms enumerate
    exact typed_pairs_map os ps (typedAxis s) (fromCoefficients (layout s).position.symm)
  unfold secondUnits filterEntries QuarticGuardQuadraticEntries.secondUnit
  dsimp only
  rw [left,right,selected_map]
  let P (p : Output n × Pos (posWidth s)) : Prop := secondSupport (typed p).2
  let test (p : ℕ × ℕ) := secondAllowed x p.2
  let emit (p : ℕ × ℕ) := secondUnit x p.1 p.2
  let checked (p : Output n × Pos (posWidth s)) := testsSecond (typed p).2
  let named (p : Output n × Pos (posWidth s)) (h : P p) : QuarticGuardEntries.Entry cs j copy :=
    entry (Request.secondUnit (typed p).1.val (typed p).1.property (typed p).2 h)
  have accepts (p : Output n × Pos (posWidth s)) : test (code p)=true ↔ P p := by
    change secondAllowed x (vectorCode p.2)=true ↔ secondSupport (fromCoefficients (layout s).position.symm p.2)
    rw [← native_position_code s p.2,native_row]
    exact QuarticNumericSecondSupport.allowed fuel s field native ((layout s).position p.2)
  have emits (p : Output n × Pos (posWidth s)) (h : P p) :
      EncodesEntry (emit (code p)) (named p h) := by
    have f : (typed p).2 = QuarticPrimaryLayout.pairingRow ((layout s).position p.2) := native_row s p.2
    have hlp (L : Position s →ₗ[Bit] Bit) (ann : secondSupport L)
        (eq : L = QuarticPrimaryLayout.pairingRow ((layout s).position p.2)) :
        EncodesEntry (secondUnit x (ord n p.1) (vectorCode p.2))
          (QuarticGuardEntries.entry (Request.secondUnit (clauses := cs) (channel := j) (copy := copy)
            (axis n p.1) (typedAxis s p.1).property L ann)) := by
      subst L
      rw [← native_position_code s p.2]
      exact second_unit fit p.1 ((layout s).position p.2) (typedAxis s p.1).property ann
    exact hlp _ h f
  let rel := @EncodesEntry s cs j copy
  have matched := @selected_pair (Output n × Pos (posWidth s)) (ℕ × ℕ) QuarticNumericLocalRows.Entry
    (QuarticGuardEntries.Entry cs j copy) P inputs code test accepts checked
    (fun p => testsSecond_correct (typed p).2) emit named rel emits
  dsimp only [rel,code,test,emit,checked,named,P,typed,x] at matched
  simp only [Function.comp_def,Function.comp_apply,typed,x]
  exact matched

end RSGPaper.QuarticNumericQuadraticLists

end

section

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200

namespace RSGPaper.QuarticNumericGuardsExact

open RSGRecognition
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericGuards
open QuarticNumericClauseInput
open QuarticNumericSATCorrect
open QuarticNumericQuadraticLists
open QuarticNumericClauseRowsCorrect
open QuarticNumericStepScheduleExact
open QuarticGraphSteps (Channel)
open QuarticNumericSAT (RawGuardClause)

theorem guards_proved (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (fit : LabFits (config fuel s)) (native : 2^posWidth s ≤ fuel.length)
    (dataRoom : 2^dataWidth s ≤ fuel.length) (model : 2^(s+1) ≤ fuel.length)
    (positive : 0 < s) (data : List RawGuardClause) (valid : ∀ c ∈ data, ValidClause s c) :
    GuardAgreement fuel s data := by
  let cs := data.map (QuarticNumericSATCorrect.decode s)
  exact matched_guards fuel s field fit native dataRoom model positive data valid
    (fun j copy => QuarticNumericQuadraticLists.first_units fit native cs j copy)
    (fun j copy => QuarticNumericQuadraticLists.second_units fuel s field fit native cs j copy)

end RSGPaper.QuarticNumericGuardsExact

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
        2 ^ RSGPaper.QuarticChannelLayout.dataWidth s ≤ List.length fuel →
          2 ^ (s + 1) ≤ List.length fuel →
            0 < s →
              ∀ (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
                (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
                  RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement fuel s data := by
  exact RSGPaper.QuarticNumericGuardsExact.guards_proved
#print axioms solution
