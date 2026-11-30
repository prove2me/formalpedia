-- Prove2me | solution 1 for RSGPaper.QuarticNumericSteps.steps_poly
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:06:04.69883+00:00
-- url     : https://prove2.me/submissions/fdf3a870-931d-4910-9719-94f92de8b3bf

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_29.hex_d8.Thm_RSGPaper_QuarticNumericSteps_channelSteps_poly
import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Finset.Prod

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearRuntime

open EIGLinearSolve
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open RSGPaper.VIGSATParser (list_all_poly)
open QMCNumericRuntime
open Polynomial

@[fun_prop] theorem xor_poly : Poly (fun x : Bool × Bool => (x.1 ^^ x.2)) := by
  have program : Poly (fun x : Bool × Bool => (x.1 || x.2) && !(x.1 && x.2)) := by fun_prop
  exact ⟨program.program.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

def addFast (x : Word × Word) : Word :=
  (x.1.zip x.2).map (fun p => p.1 ^^ p.2) ++ (x.1.drop x.2.length ++ x.2.drop x.1.length)

theorem addFast_correct (a b : Word) : addFast (a, b) = addRows a b := by
  induction a generalizing b with
  | nil => simp [addFast, addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addFast, addRows]
    | cons y b =>
      have h := ih b
      simp [addFast, addRows, ← h]

@[fun_prop] theorem addRows_poly : Poly (fun x : Word × Word => addRows x.1 x.2) := by
  have zipped : Poly (fun x : Word × Word => x.1.zip x.2) := Poly.list_zip
  have both : Poly (fun x : Word × Word => (x.1.zip x.2).map (fun p => p.1 ^^ p.2)) :=
    Poly.list_map (f := fun _ (p : Bool × Bool) => p.1 ^^ p.2) (xor_poly.comp Poly.snd) zipped
  have left : Poly (fun x : Word × Word => x.1.drop x.2.length) :=
    parser_drop_poly.comp (Poly.fst.pair (Poly.list_length.comp Poly.snd))
  have right : Poly (fun x : Word × Word => x.2.drop x.1.length) :=
    parser_drop_poly.comp (Poly.snd.pair (Poly.list_length.comp Poly.fst))
  have fast : Poly addFast := Poly.list_append.comp (both.pair (Poly.list_append.comp (left.pair right)))
  exact ⟨fast.program.congr _ (fun ⟨a, b⟩ => addFast_correct a b)⟩

end RSGPaper.EIGLinearRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

@[fun_prop] theorem div_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

@[fun_prop] theorem mod_poly : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem div_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := div_poly.comp (ha.pair hb)

@[fun_prop] theorem mod_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := mod_poly.comp (ha.pair hb)

@[fun_prop] theorem bits_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩

@[fun_prop] theorem powerOfTwo_poly : Poly powerOfTwo := by
  have zeros : Poly (fun xs : List Bool => xs.map (fun _ => false)) :=
    Poly.list_map (f := fun _ _ => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity
  exact bits_value_poly.comp (Poly.list_append.comp (zeros.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const [true])))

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

theorem testBit_bits (n i : ℕ) : n.testBit i = n.bits[i]?.getD false := by
  simpa only [Word.value_bits] using testBit_value n.bits i

@[fun_prop] theorem testBit_poly : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  let p := Poly.list_getD_comp false (RSGPaper.VIGSATParser.bits_poly.comp Poly.fst) Poly.snd
  exact ⟨p.program.congr _ (fun x => (testBit_bits x.1 x.2).symm)⟩

@[fun_prop] theorem testBit_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => (a c).testBit (b c)) := testBit_poly.comp (ha.pair hb)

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

theorem xor_value (a b : ℕ) : Word.value (EIGLinearSolve.addRows a.bits b.bits) = (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_value, getAddRows, Nat.testBit_xor, ← testBit_bits, ← testBit_bits]

@[fun_prop] theorem xorNat_poly : Poly (fun x : ℕ × ℕ => (x.1 ^^^ x.2)) := by
  have bits := RSGPaper.VIGSATParser.bits_poly
  have compute := bits_value_poly.comp (EIGLinearRuntime.addRows_poly.comp ((bits.comp Poly.fst).pair (bits.comp Poly.snd)))
  exact ⟨compute.program.congr _ (fun x => xor_value x.1 x.2)⟩

@[fun_prop] theorem xorNat_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x ^^^ b x) := xorNat_poly.comp (ha.pair hb)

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

open VIGSATParser (Clauses list_all_poly)
open scoped BigOperators

@[fun_prop] theorem xorSum_poly : Poly xorSum := by
  let fold := EIGLinearRuntime.xor_poly.program.listFoldLinear false 0 (by
    intro b a
    change (encodeBool (b ^^ a)).length ≤ (encodeBool b).length
    cases a <;> cases b <;> decide)
  let initial := (PolyProgram.identity (encodeList encodeBool)).fanout
    (PolyProgram.constant (encodeList encodeBool) encodeBool false)
  exact ⟨initial.comp fold⟩

end RSGPaper.EIGRawCoefficients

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

@[fun_prop] theorem cap_poly : Poly (fun x : Word × ℕ => cap x.1 x.2) :=
  powerOfTwo_poly.comp parser_take_poly

@[fun_prop] theorem cap_comp {A : Type} [Coding A] {fuel : A → Word} {n : A → ℕ}
    (hf : Poly fuel) (hn : Poly n) : Poly (fun x => cap (fuel x) (n x)) := cap_poly.comp (hf.pair hn)

end RSGPaper.QuarticCompilerSizes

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

@[fun_prop] theorem indices_poly : Poly indices := Poly.list_indices

@[fun_prop] theorem bits_poly : Poly (fun x : Width × ℕ => bits x.1 x.2) := by
  unfold bits
  exact Poly.list_map (f := fun (x : Width × ℕ) i => x.2.testBit i)
    (by fun_prop) (indices_poly.comp Poly.fst)

@[fun_prop] theorem multiplyBit_poly : Poly (fun x : Width × ℕ × ℕ × ℕ =>
    multiplyBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold multiplyBit
  apply xorSum_poly.comp
  apply Poly.list_map
  · apply xorSum_poly.comp
    apply Poly.list_map <;> fun_prop
  · fun_prop

@[fun_prop] theorem doubleWidth_poly : Poly doubleWidth := by unfold doubleWidth; fun_prop

@[fun_prop] theorem product_poly : Poly (fun x : Width × ℕ × ℕ => product x.1 x.2.1 x.2.2) := by
  unfold product
  apply bits_value_poly.comp
  apply Poly.list_map (f := fun (x : Width × ℕ × ℕ) i => multiplyBit x.1 x.2.1 x.2.2 i)
  · exact multiplyBit_poly.comp (g := fun x : (Width × ℕ × ℕ) × ℕ =>
      (x.1.1,x.1.2.1,x.1.2.2,x.2)) (by fun_prop)
  · fun_prop

@[fun_prop] theorem power_poly : Poly (fun x : Width × ℕ => power x.1 x.2) := by
  unfold power
  exact powerOfTwo_poly.comp parser_take_poly

attribute [local irreducible] product monic

end RSGPaper.QuarticNumericField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericReduction

open RSGRecognition
open QuarticNumericField
open EIGNumericRuntime
open EIGRawCoefficients
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem read_poly : Poly (fun x : Word × ℕ => read x.1 x.2) := Poly.list_getD false

@[fun_prop] theorem read_comp {A : Type} [Coding A] {xs : A → Word} {i : A → ℕ}
    (hxs : Poly xs) (hi : Poly i) : Poly (fun a => read (xs a) (i a)) := read_poly.comp (hxs.pair hi)

@[fun_prop] theorem toggle_poly : Poly (fun x : Word × Toggle => toggle x.1 x.2.1 x.2.2) := by
  unfold toggle
  apply Poly.list_map (f := fun (x : Word × Toggle) k =>
      if k=x.2.1 then read x.1 k ^^ x.2.2 else read x.1 k)
  · apply Poly.ite_prop
    · fun_prop
    · exact EIGLinearRuntime.xor_poly.comp (g := fun x : (Word × Toggle) × ℕ =>
        (read x.1.1 x.2,x.1.2.2)) (by fun_prop)
    · fun_prop
  · exact indices_poly.comp Poly.fst

theorem toggle_length (xs : Word) (i : ℕ) (bit : Bool) : (toggle xs i bit).length = xs.length := by
  simp [toggle,indices]

private theorem encoded_length (xs : Word) : (encodeList encodeBool xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [EncodedList.cons_length,ih,List.length_cons]
    change 2*1+1+3*xs.length = 3*(xs.length+1)
    omega

@[fun_prop] theorem toggleAll_poly : Poly (fun x : Word × List Toggle => toggleAll x.1 x.2) := by
  let step := toggle_poly.program.listFoldLinear ((0,false) : Toggle) 0 (by
    intro x y
    change (encodeList encodeBool (toggle x y.1 y.2)).length ≤ (encodeList encodeBool x).length + _
    rw [encoded_length,encoded_length,toggle_length]
    simp)
  exact ⟨((PolyProgram.snd (enc : Word → Word) (enc : List Toggle → Word)).fanout
    (PolyProgram.fst (enc : Word → Word) (enc : List Toggle → Word))).comp step⟩

theorem toggleAll_length (xs : Word) (steps : List Toggle) : (toggleAll xs steps).length = xs.length := by
  induction steps generalizing xs with
  | nil => rfl
  | cons s steps ih =>
    change (toggleAll (toggle xs s.1 s.2) steps).length = _
    rw [ih,toggle_length]

@[fun_prop] theorem shiftSteps_poly :
    Poly (fun x : Width × ℕ × ℕ => shiftSteps x.1 x.2.1 x.2.2) := by
  unfold shiftSteps
  apply Poly.list_map (f := fun (x : Width × ℕ × ℕ) i => (x.2.2-x.1.length+i,x.2.1.testBit i))
  · fun_prop
  · exact indices_poly.comp Poly.fst

@[fun_prop] theorem pass_poly : Poly (fun x : Word × Step => pass x.1 x.2) := by
  unfold pass
  apply Poly.ite
  · fun_prop
  · have toggleHead : Poly (fun x : Word × Step => toggle x.1 x.2.2.2 true) :=
      toggle_poly.comp (g := fun x : Word × Step => (x.1,x.2.2.2,true)) (by fun_prop)
    exact toggleAll_poly.comp (toggleHead.pair (shiftSteps_poly.comp Poly.snd))
  · exact Poly.fst

theorem pass_length (xs : Word) (step : Step) : (pass xs step).length = xs.length := by
  rcases step with ⟨width,lower,degree⟩
  unfold pass
  dsimp only
  split
  · rw [toggleAll_length,toggle_length]
  · rfl

@[fun_prop] theorem reductionSteps_poly : Poly (fun x : Width × ℕ => reductionSteps x.1 x.2) := by
  unfold reductionSteps
  apply Poly.list_map (f := fun (x : Width × ℕ) i => (x.1,x.2,2*x.1.length-1-i))
  · fun_prop
  · exact indices_poly.comp Poly.fst

@[fun_prop] theorem reduce_poly : Poly (fun x : Width × ℕ × Word => reduce x.1 x.2.1 x.2.2) := by
  let step := pass_poly.program.listFoldLinear (([],0,0) : Step) 0 (by
    intro x y
    change (encodeList encodeBool (pass x y)).length ≤ (encodeList encodeBool x).length + _
    rw [encoded_length,encoded_length,pass_length]
    simp)
  have prep : Poly (fun x : Width × ℕ × Word => (reductionSteps x.1 x.2.1,x.2.2)) :=
    (reductionSteps_poly.comp (g := fun x : Width × ℕ × Word => (x.1,x.2.1)) (by fun_prop)).pair
      (Poly.snd.comp Poly.snd)
  exact ⟨prep.program.comp step⟩

@[fun_prop] theorem multiplyMod_poly : Poly (fun x : Width × ℕ × ℕ × ℕ =>
    multiplyMod x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let columns (x : Width × ℕ × ℕ × ℕ) := bits (doubleWidth x.1) (product x.1 x.2.2.1 x.2.2.2)
  have columnsPoly : Poly columns := bits_poly.comp
    ((doubleWidth_poly.comp Poly.fst).pair
      (product_poly.comp (g := fun x : Width × ℕ × ℕ × ℕ => (x.1,x.2.2.1,x.2.2.2)) (by fun_prop)))
  have scratch : Poly (fun x : Width × ℕ × ℕ × ℕ => (x.1,x.2.1,columns x)) :=
    Poly.fst.pair ((Poly.fst.comp Poly.snd).pair columnsPoly)
  have length : Poly (fun x : Width × ℕ × ℕ × ℕ => x.1.length) :=
    Poly.list_length.comp Poly.fst
  exact bits_value_poly.comp (parser_take_poly.comp ((reduce_poly.comp scratch).pair length))

end RSGPaper.QuarticNumericReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericFieldOps

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticNumericField
open QuarticNumericReduction
open OAI.MetricKMedian.Binary.Automatic

abbrev FieldInput := Width × ℕ × ℕ

@[fun_prop] theorem cube_poly : Poly (fun x : FieldInput => cube x.1 x.2.1 x.2.2) := by
  unfold cube
  have square : Poly (fun x : FieldInput => multiplyMod x.1 x.2.1 x.2.2 x.2.2) :=
    multiplyMod_poly.comp (g := fun x : FieldInput => (x.1,x.2.1,x.2.2,x.2.2)) (by fun_prop)
  exact multiplyMod_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair (square.pair (Poly.snd.comp Poly.snd))))

@[fun_prop] theorem polar_poly : Poly (fun x : Width × ℕ × ℕ × ℕ => polar x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold polar
  let A := Width × ℕ × ℕ × ℕ
  have squareA : Poly (fun x : A => multiplyMod x.1 x.2.1 x.2.2.1 x.2.2.1) :=
    multiplyMod_poly.comp (g := fun x : A => (x.1,x.2.1,x.2.2.1,x.2.2.1)) (by (try dsimp [A]); fun_prop)
  have squareB : Poly (fun x : A => multiplyMod x.1 x.2.1 x.2.2.2 x.2.2.2) :=
    multiplyMod_poly.comp (g := fun x : A => (x.1,x.2.1,x.2.2.2,x.2.2.2)) (by (try dsimp [A]); fun_prop)
  have left := multiplyMod_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair
    (squareA.pair (Poly.snd.comp (Poly.snd.comp Poly.snd)))))
  have right := multiplyMod_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.snd)).pair squareB)))
  exact xorNat_comp left right

private theorem xor_size (a b : ℕ) : (a ^^^ b).bits.length ≤ a.bits.length+b.bits.length := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  apply Nat.xor_lt_two_pow
  · exact Nat.size_le.mp (Nat.le_add_right (Nat.size a) (Nat.size b))
  · exact Nat.size_le.mp (Nat.le_add_left (Nat.size b) (Nat.size a))

@[fun_prop] theorem xorCodes_poly : Poly xorCodes := by
  let step := xorNat_poly.program.listFoldLinear 0 1 (by
    intro a b
    change (a ^^^ b).bits.length ≤ a.bits.length+1*(2*b.bits.length+1)
    have size := xor_size a b
    omega)
  exact ⟨(Poly.identity.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)).program.comp step⟩

@[fun_prop] theorem squarefree_poly : Poly (fun x : FieldInput => squarefree x.1 x.2.1 x.2.2) := by
  unfold squarefree
  have row : Poly (fun x : FieldInput × ℕ =>
      if x.1.2.2.testBit x.2 then cube x.1.1 x.1.2.1 (power x.1.1 x.2) else 0) := by
    have unit : Poly (fun x : FieldInput × ℕ => power x.1.1 x.2) :=
      power_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)
    have cubed := cube_poly.comp ((Poly.fst.comp Poly.fst).pair
      ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair unit))
    exact Poly.ite (testBit_comp (Poly.snd.comp (Poly.snd.comp Poly.fst)) Poly.snd) cubed
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
  exact xorNat_comp cube_poly (xorCodes_poly.comp (Poly.list_map (f := fun (x : FieldInput) i =>
    if x.2.2.testBit i then cube x.1 x.2.1 (power x.1 i) else 0) row (indices_poly.comp Poly.fst)))

end RSGPaper.QuarticNumericFieldOps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericData

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticNumericField
open QuarticChannelLayout
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem firstGroup_poly : Poly firstGroup :=
  Poly.fst.comp (Poly.list_getD_comp (0,1) (Automatic.Poly.const pairEnds) Poly.identity)

@[fun_prop] theorem secondGroup_poly : Poly secondGroup :=
  Poly.snd.comp (Poly.list_getD_comp (0,1) (Automatic.Poly.const pairEnds) Poly.identity)

@[fun_prop] theorem group_poly : Poly (fun x : ℕ × ℕ => group x.1 x.2) := by
  unfold group
  fun_prop

@[fun_prop] theorem coreWidth_poly : Poly coreWidth := by unfold coreWidth dataWidth; fun_prop

@[fun_prop] theorem widthTokens_poly : Poly (fun x : Word × ℕ => widthTokens x.1 x.2) :=
  parser_take_poly.comp (Poly.fst.pair (coreWidth_poly.comp Poly.snd))

@[fun_prop] theorem digit_poly : Poly (fun x : ℕ × ℕ × ℕ => digit x.1 x.2.1 x.2.2) := by unfold digit; fun_prop

@[fun_prop] theorem literalBit_poly :
    Poly (fun x : ℕ × ℕ × Bool × ℕ => literalBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by unfold literalBit; fun_prop

@[fun_prop] theorem literal_poly : Poly (fun x : Word × ℕ × ℕ × Bool => literal x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold literal
  let S := Word × ℕ × ℕ × Bool
  have input : Poly (fun x : S => widthTokens x.1 x.2.1) :=
    widthTokens_poly.comp (g := fun x : S => (x.1,x.2.1)) (by dsimp [S]; fun_prop)
  have values : Poly (fun x : S × ℕ => literalBit x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
    literalBit_poly.comp (g := fun x : S × ℕ => (x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)) (by dsimp [S]; fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : S) i => literalBit x.2.1 x.2.2.1 x.2.2.2 i)
    values (indices_poly.comp input))

@[fun_prop] theorem excludeBit_poly :
    Poly (fun x : ℕ × ℕ × ℕ × ℕ => excludeBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold excludeBit
  have grp : Poly (fun x : ℕ × ℕ × ℕ × ℕ => group x.1 x.2.2.2) :=
    group_poly.comp (g := fun x : ℕ × ℕ × ℕ × ℕ => (x.1,x.2.2.2)) (by fun_prop)
  exact Poly.bool_and.comp ((Poly.bool_not.comp (Poly.nat_eq_comp grp (Poly.fst.comp Poly.snd))).pair
    (testBit_comp (Poly.fst.comp (Poly.snd.comp Poly.snd)) (Poly.snd.comp (Poly.snd.comp Poly.snd))))

@[fun_prop] theorem exclude_poly : Poly (fun x : Word × ℕ × ℕ × ℕ => exclude x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold exclude
  let S := Word × ℕ × ℕ × ℕ
  have input : Poly (fun x : S => widthTokens x.1 x.2.1) :=
    widthTokens_poly.comp (g := fun x : S => (x.1,x.2.1)) (by dsimp [S]; fun_prop)
  have values : Poly (fun x : S × ℕ => excludeBit x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
    excludeBit_poly.comp (g := fun x : S × ℕ => (x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)) (by dsimp [S]; fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : S) i => excludeBit x.2.1 x.2.2.1 x.2.2.2 i)
    values (indices_poly.comp input))

end RSGPaper.QuarticNumericData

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

@[fun_prop] theorem splice_poly : Poly (fun x : Word × ℕ × ℕ × ℕ =>
    splice x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold splice
  fun_prop

@[fun_prop] theorem splice_comp {A : Type} [Coding A] {fuel : A → Word} {width low upper : A → ℕ}
    (hF : Poly fuel) (hW : Poly width) (hL : Poly low) (hU : Poly upper) :
    Poly (fun x => splice (fuel x) (width x) (low x) (upper x)) :=
  splice_poly.comp (hF.pair (hW.pair (hL.pair hU)))

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericProfile

open RSGRecognition
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticProfileMatrix
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem factorStart_poly : Poly (fun x : ℕ × ℕ => factorStart x.1 x.2) := by
  unfold factorStart
  fun_prop

end RSGPaper.QuarticNumericProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericDirections

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericField
open QuarticNumericData
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem fieldSize_poly : Poly fieldSize := by unfold fieldSize; fun_prop

@[fun_prop] theorem nativeSize_poly : Poly nativeSize := by unfold nativeSize; fun_prop

@[fun_prop] theorem fieldTokens_poly : Poly (fun x : Word × ℕ => fieldTokens x.1 x.2) :=
  parser_take_poly.comp (Poly.fst.pair (fieldSize_poly.comp Poly.snd))

@[fun_prop] theorem inputNative_poly : Poly (fun x : Config × ℕ => inputNative x.1 x.2) := by
  unfold inputNative
  let A := Config × ℕ
  have width : Poly (fun x : A => fieldTokens x.1.1 x.1.2.1) :=
    fieldTokens_poly.comp (g := fun x : A => (x.1.1,x.1.2.1)) (by (try dsimp [A]); fun_prop)
  have removed : Poly (fun x : A => exclude x.1.1 x.1.2.1 0 x.2) :=
    exclude_poly.comp (g := fun x : A => (x.1.1,x.1.2.1,0,x.2)) (by (try dsimp [A]); fun_prop)
  have modCode : Poly (fun x : A => x.1.2.2) := by (try dsimp [A]); fun_prop
  have a := QuarticNumericFieldOps.squarefree_poly.comp (width.pair (modCode.pair Poly.snd))
  have b := QuarticNumericFieldOps.polar_poly.comp (width.pair (modCode.pair (Poly.snd.pair removed)))
  exact splice_comp (Poly.fst.comp Poly.fst) (by (try dsimp [A]); fun_prop) Poly.snd (xorNat_comp a b)

@[fun_prop] theorem direction_poly : Poly (fun x : Config × ℕ => direction x.1 x.2) := by
  unfold direction
  have basePower : Poly (fun x : Config × ℕ => cap x.1.1 (2*nativeSize x.1.2.1)) :=
    cap_comp (Poly.fst.comp Poly.fst) (by fun_prop)
  exact Poly.nat_add.comp (inputNative_poly.pair basePower)

end RSGPaper.QuarticNumericDirections

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticNumericNative

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericData
open QuarticNumericDirections
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem positionSize_poly : Poly positionSize := by unfold positionSize; fun_prop

attribute [local irreducible] assemble lower upper high masked dotNative select profilePart

end RSGPaper.QuarticNumericNative

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace RSGPaper.QuarticNumericGuards

open RSGRecognition
open QuarticNumericLocalRows
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericData
open QuarticNumericCouplers
open QuarticNumericSAT (RawGuardLiteral RawGuardClause)
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

variable {A B : Type}

@[fun_prop] theorem literalIndex_poly : Poly (fun x : ℕ × RawGuardClause => literalIndex x.1 x.2) := by
  unfold literalIndex
  exact Poly.list_findIdx (f := fun (x : ℕ × RawGuardClause) (l : RawGuardLiteral) =>
    decide (l.1=x.1)) (by fun_prop) Poly.snd

@[fun_prop] theorem channelInput_poly :
    Poly (fun x : Config × ℕ × RawGuardClause => channelInput x.1 x.2.1 x.2.2) := by
  unfold channelInput
  let A := Config × ℕ × RawGuardClause
  have cs : Poly (fun x : A => x.2.2) := Poly.snd.comp Poly.snd
  have i : Poly (fun x : A => literalIndex x.2.1 x.2.2) := literalIndex_poly.comp Poly.snd
  have raw := Poly.list_getD_comp ((0,0,false) : RawGuardLiteral) cs i
  have u := literal_poly.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair (Poly.snd.comp raw)))
  exact Poly.ite_prop (Poly.nat_lt_comp i (Poly.list_length.comp cs))
    ((Automatic.Poly.const true).pair u) (Automatic.Poly.const (false,0))

attribute [local irreducible] channelInput secondClause

attribute [local irreducible] allowAux auxiliaryClause

attribute [local irreducible] quadraticRows auxiliaryRows shared

end RSGPaper.QuarticNumericGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace RSGPaper.QuarticNumericSteps

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLocalRows
open QuarticNumericData
open QuarticNumericCouplers
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticNumericLayout
open QuarticNumericSAT (RawGuardClause)
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

attribute [local irreducible] splice firstMask secondMask unit high lower upper dotNative
attribute [local irreducible] QuarticNumericGuards.allEntries QuarticNumericGuards.channelInput direction

@[fun_prop] theorem shiftInto_poly : Poly (fun x : Config × ℕ × ℕ × ℕ =>
    shiftInto x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold shiftInto
  have args : Poly (fun x : Config × ℕ × ℕ × ℕ => (x.2.1,x.2.2.1)) := by fun_prop
  exact splice_comp (Poly.fst.comp Poly.fst) (factorStart_poly.comp args) (Automatic.Poly.const 0)
    (Poly.snd.comp (Poly.snd.comp Poly.snd))

@[fun_prop] theorem posAt_poly : Poly (fun x : Config × ℕ × ℕ => posAt x.1 x.2.1 x.2.2) := by
  unfold posAt
  exact shiftInto_poly.comp (Poly.fst.pair ((positionSize_poly.comp (Poly.fst.comp
    (Poly.snd.comp Poly.fst))).pair Poly.snd))

attribute [local irreducible] posAt labAt

attribute [local irreducible] comparisonMask

attribute [local irreducible] geometry comparisonPos comparisonRows guardPosition guardRows

attribute [local irreducible] atPosition

@[fun_prop] theorem clausePart_poly : Poly (fun x : Config × RawGuardClause × ℕ => clausePart x.1 x.2.1 x.2.2) := by
  unfold clausePart
  let A := Config × RawGuardClause × ℕ
  have cfg : Poly (fun x : A => x.1) := Poly.fst
  have clause : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have j : Poly (fun x : A => x.2.2) := Poly.snd.comp Poly.snd
  have data := Poly.snd.comp (QuarticNumericGuards.channelInput_poly.comp (cfg.pair (j.pair clause)))
  exact posAt_poly.comp (cfg.pair ((Poly.nat_mul.comp ((Automatic.Poly.const 2).pair j)).pair
    (direction_poly.comp (cfg.pair data))))

attribute [local irreducible] clausePart

@[fun_prop] theorem clauseStep_poly : Poly (fun x : Config × RawGuardClause => clauseStep x.1 x.2) := by
  unfold clauseStep
  have part (j : ℕ) : Poly (fun x : Config × RawGuardClause => clausePart x.1 x.2 j) :=
    clausePart_poly.comp (Poly.fst.pair (Poly.snd.pair (Automatic.Poly.const j)))
  exact (xorNat_comp (xorNat_comp (xorNat_comp (xorNat_comp (xorNat_comp (xorNat_comp (part 0)
    (part 1)) (part 2)) (part 3)) (part 4)) (part 5)) (part 6)).pair (Automatic.Poly.const [])

@[fun_prop] theorem binarySteps_poly : Poly binarySteps := by
  unfold binarySteps
  have mark (i : ℕ) : Poly (fun x : Config => (posAt x i 1,([] : List ℕ))) :=
    (posAt_poly.comp (Poly.identity.pair (Automatic.Poly.const (i,1)))).pair (Automatic.Poly.const [])
  exact Poly.list_cons.comp ((mark 14).pair (Poly.list_cons.comp ((mark 15).pair (Automatic.Poly.const []))))

attribute [local irreducible] channelSteps clauseStep binarySteps

@[fun_prop] theorem steps_poly_proved : Poly steps := by
  unfold steps
  have channels := Poly.list_flatMap (f := channelSteps) channelSteps_poly (Automatic.Poly.const (List.range 7))
  have binary : Poly (fun x : Plan => binarySteps x.1.1) := binarySteps_poly.comp (Poly.fst.comp Poly.fst)
  have clauses := Poly.list_map (f := fun (x : Plan) c => clauseStep x.1.1 c)
    (clauseStep_poly.comp ((Poly.fst.comp (Poly.fst.comp Poly.fst)).pair Poly.snd)) Poly.snd
  exact Poly.list_append.comp ((Poly.list_append.comp (channels.pair binary)).pair clauses)

end RSGPaper.QuarticNumericSteps

end

theorem solution :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericSteps.steps := by
  exact RSGPaper.QuarticNumericSteps.steps_poly_proved
#print axioms solution
