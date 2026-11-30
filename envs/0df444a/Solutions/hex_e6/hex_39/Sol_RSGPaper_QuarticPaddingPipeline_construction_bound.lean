-- Prove2me | solution 1 for RSGPaper.QuarticPaddingPipeline.construction_bound
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:09:10.040084+00:00
-- url     : https://prove2.me/submissions/c4d35416-bc68-4d67-bc39-5258fb950ef6

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Analysis.SpecialFunctions.Log.Base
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

section

set_option autoImplicit false

namespace RSGRecognition.FormulaEncoding

def literalWord (literal : Literal) : Word :=
  literal.2 :: frame literal.1.bits

theorem formulaWord_cons (clause : Clause) (rest : Formula) :
    formulaWord (clause :: rest) =
      literalWord (clause 0) ++ literalWord (clause 1) ++
        literalWord (clause 2) ++ formulaWord rest := by
  simp [formulaWord, literalWord, List.ofFn_succ, List.append_assoc]

private theorem encodePosNum_bits (n : PosNum) :
    Computability.encodePosNum n = Nat.bits (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
      change false :: Computability.encodePosNum n = Nat.bits ((n : ℕ) + (n : ℕ))
      rw [← two_mul, Nat.bit0_bits n (Nat.ne_of_gt (PosNum.cast_pos n)), ih]
  | bit1 n ih =>
      change true :: Computability.encodePosNum n = Nat.bits ((n : ℕ) + (n : ℕ) + 1)
      rw [← two_mul, Nat.bit1_bits, ih]

private theorem encodeNat_bits (n : ℕ) : Computability.encodeNat n = n.bits := by
  change Computability.encodeNum (n : Num) = Nat.bits n
  generalize h : (n : Num) = numeral
  have hn : (numeral : ℕ) = n := by
    rw [← h]
    exact Num.to_of_nat n
  cases numeral with
  | zero =>
      have zero : n = 0 := by simpa using hn.symm
      subst n
      rfl
  | pos n' =>
      change Computability.encodePosNum n' = Nat.bits n
      rw [← hn]
      exact encodePosNum_bits n'

private theorem firstFalse (n : ℕ) (rest : Word) :
    (List.replicate n true ++ false :: rest).findIdx (!·) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.findIdx_cons, ih]

private def readFrame (word : Word) : Word × Word :=
  let n := word.findIdx (!·)
  let rest := word.drop (n + 1)
  (rest.take n, rest.drop n)

private theorem readFrame_append (bits suffix : Word) :
    readFrame (frame bits ++ suffix) = (bits, suffix) := by
  have shaped : frame bits ++ suffix = List.replicate bits.length true ++ false :: (bits ++ suffix) := by
    simp [frame, List.append_assoc]
  rw [shaped, readFrame, firstFalse]
  have discardPrefix : (List.replicate bits.length true ++ false :: (bits ++ suffix)).drop
      (bits.length + 1) = bits ++ suffix := by
    rw [List.drop_append]
    simp
  simp only [discardPrefix, List.take_left, List.drop_left]

private def readLiteral : Word → Option (Literal × Word)
  | [] => none
  | sign :: word =>
      let (bits, rest) := readFrame word
      some ((Computability.decodeNat bits, sign), rest)

private theorem readLiteral_append (literal : Literal) (suffix : Word) :
    readLiteral (literalWord literal ++ suffix) = some (literal, suffix) := by
  rcases literal with ⟨index, sign⟩
  simp [literalWord, readLiteral, readFrame_append, ← encodeNat_bits]

private def readClause (word : Word) : Option (Clause × Word) := do
  let (a, rest) ← readLiteral word
  let (b, rest) ← readLiteral rest
  let (c, rest) ← readLiteral rest
  return (![a, b, c], rest)

private theorem readClause_append (clause : Clause) (suffix : Word) :
    readClause
        (literalWord (clause 0) ++ literalWord (clause 1) ++
          literalWord (clause 2) ++ suffix) =
      some (clause, suffix) := by
  have hclause : ![clause 0, clause 1, clause 2] = clause := by
    funext i
    fin_cases i <;> rfl
  simp [readClause, List.append_assoc, readLiteral_append, hclause]

private def readFormula : ℕ → Word → Option Formula
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bit :: word => do
      let (clause, suffix) ← readClause (bit :: word)
      (readFormula fuel suffix).map (clause :: ·)

private theorem readFormula_cons (fuel : ℕ) (clause : Clause) (rest : Formula) :
    readFormula (fuel + 1) (formulaWord (clause :: rest)) =
      (readFormula fuel (formulaWord rest)).map (clause :: ·) := by
  rw [formulaWord_cons]
  have hread := readClause_append clause (formulaWord rest)
  cases hword : literalWord (clause 0) ++ literalWord (clause 1) ++
      literalWord (clause 2) ++ formulaWord rest with
  | nil =>
      simp [literalWord] at hword
  | cons bit word =>
      rw [hword] at hread
      simp [readFormula, hread]

private theorem readFormula_formulaWord (formula : Formula) (fuel : ℕ)
    (enough : formula.length ≤ fuel) :
    readFormula fuel (formulaWord formula) = some formula := by
  induction formula generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons clause rest ih =>
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
          rw [readFormula_cons, ih fuel (by simpa using enough)]
          rfl

theorem formulaWord_injective : Function.Injective formulaWord := by
  intro a b equal
  have ha := readFormula_formulaWord a (a.length + b.length) (by omega)
  have hb := readFormula_formulaWord b (a.length + b.length) (by omega)
  rw [equal, hb] at ha
  exact (Option.some.inj ha).symm

end RSGRecognition.FormulaEncoding

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

def toClause (t : Triple) : Clause := ![t.1, t.2.1, t.2.2]
def toFormula (cs : Clauses) : Formula := cs.map toClause

@[simp] theorem toClause_fromClause (c : Clause) : toClause (fromClause c) = c := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem toFormula_fromFormula (F : Formula) : toFormula (fromFormula F) = F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change toClause (fromClause c) :: toFormula (fromFormula cs) = c :: cs
    rw [toClause_fromClause, ih]

theorem renderLiteral_eq (l : Literal) :
    renderLiteral l = RSGRecognition.FormulaEncoding.literalWord l := by
  simp [renderLiteral, RSGRecognition.FormulaEncoding.literalWord, RSGRecognition.frame]

theorem renderFormula_eq (cs : Clauses) : renderFormula cs = formulaWord (toFormula cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change renderClause c ++ renderFormula cs = formulaWord (toClause c :: toFormula cs)
    rw [ih, RSGRecognition.FormulaEncoding.formulaWord_cons]
    simp only [renderClause, renderLiteral_eq, List.append_assoc]
    rfl

private theorem readLiteral_append (l : Literal) (tail : RSGRecognition.Word) :
    readLiteral (renderLiteral l ++ tail) = (l, tail) := by
  rcases l with ⟨n, sign⟩
  have numberFrame : (n.bits.map (fun _ => true) ++ false :: n.bits) =
      QuantumMaxCutEnergy.encodeNumber n := by
    simp [QuantumMaxCutEnergy.encodeNumber, QMCNumericRuntime.encodeNat_eq_bits]
  change readLiteral (sign :: ((n.bits.map (fun _ => true) ++ false :: n.bits) ++ tail)) = _
  rw [numberFrame]
  simp [readLiteral, QMCNumericRuntime.readNat_append]

private theorem readClause_append (c : Triple) (tail : RSGRecognition.Word) :
    readClause (renderClause c ++ tail) = (c, tail) := by
  rcases c with ⟨a, b, c⟩
  simp [readClause, renderClause, List.append_assoc, readLiteral_append]

private theorem fold_empty (fuel : RSGRecognition.Word) (cs : Clauses) :
    fuel.foldl step ([], cs) = ([], cs) := by
  induction fuel with
  | nil => rfl
  | cons b fuel ih => simpa only [List.foldl_cons, step, List.isEmpty_nil, if_true] using ih

private theorem fold_render (cs : Clauses) (fuel : RSGRecognition.Word) (acc : Clauses)
    (enough : cs.length ≤ fuel.length) :
    fuel.foldl step (renderFormula cs, acc) = ([], cs.reverse ++ acc) := by
  induction cs generalizing fuel acc with
  | nil => simpa [renderFormula] using fold_empty fuel acc
  | cons c cs ih =>
    cases fuel with
    | nil => simp at enough
    | cons b fuel =>
      have rest : cs.length ≤ fuel.length := by simpa using enough
      have next : renderFormula (c :: cs) = renderClause c ++ renderFormula cs := rfl
      have nonempty : (renderFormula (c :: cs)).isEmpty = false := by
        simp [next, renderClause, renderLiteral]
      change fuel.foldl step (step (renderFormula (c :: cs), acc) b) = _
      rw [show step (renderFormula (c :: cs), acc) b = (renderFormula cs, c :: acc) by
        unfold step
        change (if (renderFormula (c :: cs)).isEmpty then _ else _) = _
        rw [nonempty]
        simp [next, readClause_append]]
      rw [ih fuel (c :: acc) rest]
      simp [List.reverse_cons, List.append_assoc]

private theorem length_render (cs : Clauses) : cs.length ≤ (renderFormula cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change cs.length + 1 ≤ (renderClause c ++ renderFormula cs).length
    rw [List.length_append]
    have nonempty : 1 ≤ (renderClause c).length := by
      simp [renderClause, renderLiteral]
    omega

@[simp] theorem parse_render (cs : Clauses) : parse (renderFormula cs) = cs := by
  simp [parse, fold_render cs _ [] (length_render cs)]

theorem threeSAT_iff_canonical (w : RSGRecognition.Word) :
    threeSAT w ↔ canonical w = true ∧ Satisfiable (toFormula (parse w)) := by
  constructor
  · rintro ⟨F, rfl, satisfiable⟩
    have rendering : renderFormula (fromFormula F) = formulaWord F := by simp [renderFormula_eq]
    rw [← rendering]
    simp [canonical, satisfiable]
  · rintro ⟨encoded, satisfiable⟩
    exact ⟨toFormula (parse w), (beq_iff_eq.mp encoded).symm.trans (renderFormula_eq _), satisfiable⟩

/-! The computation certificate for the parser and validity check. -/

section Runtime

open QMCNumericRuntime

end Runtime
end RSGPaper.VIGSATParser

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

theorem scaleTwo_length (p : ℕ) (fuel : List Bool) : (scaleTwo p fuel).length = 2 ^ p * fuel.length := by
  induction p with
  | zero => simp [scaleTwo]
  | succ p ih => simp only [scaleTwo, List.length_append, ih, pow_succ]; ring

end RSGPaper.EIGNumericRuntime

end

section

-- Machine simulation adapted from Prove2me submission 70c7eb16-aa64-45fc-9619-d6fd621972a7.
-- https://prove2.me/theorems/5b3ff7b0-a6cd-4c33-b40a-6fd6334ba249

set_option autoImplicit true

open Turing

/-!
# Core of a general composition lemma for `Turing.TM2ComputableInPolyTime`

Given two machines `tm₁`, `tm₂` we build the stack/key/state packaging in which `tm₁` and `tm₂` can
run inside one machine:

* `Key := tm₁.K ⊕ (tm₂.K ⊕ Unit)` — the two machines' stacks plus one temporary stack (used to
  reverse the copied word, because stacks are LIFO);
* `Gam` — the corresponding (dependent) stack alphabets;
* `Lab := tm₁.Λ ⊕ (Unit ⊕ tm₂.Λ)` — the two label sets plus a copy-phase label;
* `Sta := tm₁.σ × (tm₂.σ × Option (tm₂.Γ tm₂.k₀))` — both internal states plus a one-symbol buffer.

`tr₁`/`tr₂` push each machine's statements through this packaging, and `stepAux_tr₁`/`stepAux_tr₂`
are the exact one-step commutation lemmas: one composite step simulates one step of the machine.
-/

namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

end CompCore

end Turing

namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

end CompCore

end Turing

namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)
variable {βΓ : Type} [Inhabited βΓ]

end CompCore

end Turing

namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)
variable {βΓ : Type} [Inhabited βΓ]

end CompCore

end Turing

/-! ## Exit stage (ported verbatim from the swarm's ExitStage.lean) -/

namespace QMCExit

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ : Type*} {σ : Type*}

open Turing.TM2.Stmt

/-! ### Utilities on `EvalsToInTime` -/

/-! ### The drain loop -/

variable {M : Λ → Turing.TM2.Stmt Γ Λ σ} {k : K} {A C N : Λ} {flag : σ → Bool}
  {mark : σ → Bool → σ}

/-! ### Rewriting the endpoints of an `EvalsToInTime` -/

/-! ### Bridge to `TM2OutputsInTime` -/

/-! ### The final halt step -/

/-! ### End-to-end exit stage for a bundled machine -/

end QMCExit

namespace Turing

namespace CompCore

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]

end CompCore

end Turing

/-! ### Growth and size bounds (from the swarm's `Growth.lean`) -/

attribute [instance] Turing.FinTM2.kDecidableEq Turing.FinTM2.kFin Turing.FinTM2.ΛFin
  Turing.FinTM2.σFin Turing.FinTM2.Γk₀Fin

namespace Turing

namespace TM2

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- The number of `push` statements executed inside a single statement chain.

A single `TM2.step` runs a whole chain (`push`/`peek`/`pop`/`load`/`branch` continue within the
same step), ending at `goto` or `halt`; `pushes` therefore bounds the number of symbols that a step
can add to the stacks. -/
def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushes q
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ => 0
  | .halt => 0

variable [Fintype K] [DecidableEq K]

/-- Total number of symbols stored on all stacks. -/
def volume (s : (k : K) → List (Γ k)) : ℕ := ∑ k, (s k).length

theorem length_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    (fun j => (Function.update s k v j).length) =
      Function.update (fun j => (s j).length) k v.length := by
  funext j
  by_cases h : j = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem volume_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    volume (Function.update s k v) + (s k).length = volume s + v.length := by
  classical
  unfold volume
  rw [length_update, Finset.sum_update_of_mem (Finset.mem_univ k)]
  have hh := Finset.sum_erase_add (Finset.univ : Finset K) (fun j => (s j).length)
    (Finset.mem_univ k)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

theorem stepAux_volume (q : Stmt Γ Λ σ) (v : σ) (s : (k : K) → List (Γ k)) :
    volume (TM2.stepAux q v s).stk ≤ volume s + pushes q := by
  induction q generalizing v s with
  | push k g q ih =>
      have hv := volume_update s k (g v :: s k)
      simp only [List.length_cons] at hv
      have hq := ih v (Function.update s k (g v :: s k))
      simp only [TM2.stepAux, pushes]
      omega
  | peek k g q ih => exact ih _ _
  | pop k g q ih =>
      have hv := volume_update s k (s k).tail
      have hl := List.length_tail (l := s k)
      have hq := ih (g v (s k).head?) (Function.update s k (s k).tail)
      simp only [TM2.stepAux, pushes]
      omega
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v
      · simp only [TM2.stepAux, hg, Bool.cond_false, pushes]
        exact (ihr v s).trans (Nat.add_le_add_left (le_max_right (pushes q) _) _)
      · simp only [TM2.stepAux, hg, Bool.cond_true, pushes]
        exact (ihq v s).trans (Nat.add_le_add_left (le_max_left _ (pushes r)) _)
  | goto g => simp only [TM2.stepAux, pushes, Nat.add_zero]; exact le_refl _
  | halt => simp only [TM2.stepAux, pushes, Nat.add_zero]; exact le_refl _

end TM2

open TM2 in
/-- Number of symbols a machine can add to all of its stacks in one step, summed over its program. -/
noncomputable def FinTM2.growth (tm : FinTM2) : ℕ := ∑ l, TM2.pushes (tm.m l)

namespace FinTM2

variable (tm : FinTM2)

theorem flip_bind_none : (flip bind tm.step) (none : Option tm.Cfg) = none := rfl

theorem flip_bind_some (c : tm.Cfg) : (flip bind tm.step) (some c) = tm.step c := rfl

theorem step_volume {a b : tm.Cfg} (h : tm.step a = some b) :
    TM2.volume b.stk ≤ TM2.volume a.stk + tm.growth := by
  classical
  obtain ⟨l, v, s⟩ := a
  cases l with
  | none => exact absurd h (by simp [FinTM2.step, TM2.step])
  | some l =>
      have hb : b = TM2.stepAux (tm.m l) v s := (Option.some.inj h).symm
      rw [hb, FinTM2.growth]
      refine (TM2.stepAux_volume _ _ _).trans (Nat.add_le_add_left ?_ _)
      exact Finset.single_le_sum (f := fun x => TM2.pushes (tm.m x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

theorem iterate_volume (tm : FinTM2) : ∀ (m : ℕ) (a b : tm.Cfg),
    (flip bind tm.step)^[m] (some a) = some b →
      TM2.volume b.stk ≤ TM2.volume a.stk + m * tm.growth
  | 0, a, b, h => by
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h; simp
  | m + 1, a, b, h => by
      rw [Function.iterate_succ_apply'] at h
      cases hprev : (flip bind tm.step)^[m] (some a) with
      | none => rw [hprev, tm.flip_bind_none] at h; exact absurd h (by simp)
      | some c =>
          rw [hprev, tm.flip_bind_some] at h
          have ih := iterate_volume tm m a c hprev
          have hs := tm.step_volume h
          have hmul : (m + 1) * tm.growth = m * tm.growth + tm.growth := Nat.succ_mul _ _
          rw [hmul]
          omega

theorem volume_initList (s : List (tm.Γ tm.k₀)) : TM2.volume (initList tm s).stk = s.length := by
  classical
  unfold TM2.volume
  rw [Finset.sum_eq_single tm.k₀]
  · simp [initList]
  · intro k _ hk
    simp only [initList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem volume_haltList (s : List (tm.Γ tm.k₁)) : TM2.volume (haltList tm s).stk = s.length := by
  classical
  unfold TM2.volume
  rw [Finset.sum_eq_single tm.k₁]
  · simp [haltList]
  · intro k _ hk
    simp only [haltList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

end FinTM2

end Turing

namespace StateTransition

variable {α : Type*}

end StateTransition

namespace Turing

/-- **Output length bound for an arbitrary `FinTM2`.** If `tm` outputs `t` on input `s` within `n`
steps, then `t` has at most `s.length + n * growth` symbols. -/
theorem TM2OutputsInTime.output_length_le {tm : FinTM2} {s : List (tm.Γ tm.k₀)}
    {t : List (tm.Γ tm.k₁)} {n : ℕ}
    (h : TM2OutputsInTime tm s (some t) n) : t.length ≤ s.length + n * tm.growth := by
  have hvol := tm.iterate_volume h.steps (initList tm s) (haltList tm t) h.evals_in_steps
  rw [tm.volume_initList, tm.volume_haltList] at hvol
  exact hvol.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end Turing

namespace Turing

namespace FinTM2

end FinTM2

end Turing

/-! ## Assembling the composite run

Now the pieces: machine 1's run (`phase₁`), the two copy passes, machine 2's run (`phase₂`).
Note that no exit stage is needed: copy pass 1 *empties* `tm₁`'s output stack, copy pass 2 empties
the temporary stack, and `tm₂`'s halting configuration has every stack but its output stack empty.
So the composite already ends in the exact halting configuration of `compTM`.
-/

namespace Turing

namespace CompCore

open Polynomial

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]

end CompCore

end Turing

namespace RSGPaper.ExactTM2Compose

open RSGRecognition
open Turing

theorem output_length {B : Type} {out : B → Word} {M : TM2ComputableAux Bool Bool}
    {f : Word → B} {w : Word} {t : ℝ}
    (h : RunsWithin out M f w t) : ((out (f w)).length : ℝ) ≤ (w.length : ℝ) + t * M.tm.growth := by
  obtain ⟨steps, bound, ⟨finished⟩⟩ := h
  have size := TM2OutputsInTime.output_length_le finished
  simp only [List.length_map] at size
  have real : ((out (f w)).length : ℝ) ≤ (w.length : ℝ) + (steps : ℝ) * M.tm.growth := by exact_mod_cast size
  exact real.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)))

end RSGPaper.ExactTM2Compose

end

section

set_option autoImplicit false

namespace RSGPaper.TimedMachine

open RSGRecognition
open OAI.MetricKMedian.Binary
open Turing

structure Program {A B : Type} (ea : A → Word) (eb : B → Word) (f : A → B) (time : A → ℕ) where
  machine : Machine
  outputs : ∀ a, TM2OutputsInTime machine.tm (ea a) (some (eb (f a))) (time a)

variable {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
  {f : A → B} {g : B → C} {T : A → ℕ} {U : B → ℕ}

def aux (p : Program ea eb f T) : TM2ComputableAux Bool Bool where
  tm := p.machine.tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem runsWithin {B : Type} {f : Word → B} {out : B → Word} {T : Word → ℕ}
    (p : Program id out f T) (w : Word) :
    RunsWithin out (aux p) f w (T w) := by
  refine ⟨T w, le_rfl, ?_⟩
  constructor
  have h := p.outputs w
  dsimp only [aux, Machine.tm, Equiv.refl] at h ⊢
  simpa only [List.map_id, id_eq] using h

end RSGPaper.TimedMachine

end

section

set_option autoImplicit false

namespace RSGPaper.SearchBound

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open TimedMachine
open Polynomial

variable {A : Type} [Coding A] [Inhabited A]

theorem poly_power (p : ℕ[X]) : ∃ C : ℕ, ∀ x : ℕ, p.eval x ≤ (x + 2) ^ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hp⟩ := hp
    obtain ⟨D, hq⟩ := hq
    let E := max C D
    refine ⟨E + 1, fun x => ?_⟩
    have left := (hp x).trans (Nat.pow_le_pow_right (by omega : 0 < x + 2) (le_max_left C D))
    have right := (hq x).trans (Nat.pow_le_pow_right (by omega : 0 < x + 2) (le_max_right C D))
    rw [eval_add, pow_succ]
    calc
      _ ≤ (x + 2) ^ E + (x + 2) ^ E := Nat.add_le_add left right
      _ = (x + 2) ^ E * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  | monomial d a =>
    refine ⟨a + d, fun x => ?_⟩
    rw [eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) a))
      (Nat.pow_le_pow_left (by omega) d)

end RSGPaper.SearchBound

end

section

set_option autoImplicit false

namespace RSGPaper.TimeEnvelope

open RSGRecognition

theorem exponent_one {e : ℝ} (nonnegative : 0 ≤ e) (w : Word) : 1 ≤ ((threeSATSize w : ℝ) + 1) ^ e := by
  have size : (1 : ℝ) ≤ (threeSATSize w : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (threeSATSize w)]
  simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) size nonnegative

theorem two_le_base {e : ℝ} (nonnegative : 0 ≤ e) (w : Word) : 2 ≤ base e w := by
  have rate : 2 ≤ (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (exponent_one nonnegative w)
  have nonneg : 0 ≤ (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e := by positivity
  calc
    _ ≤ _ := rate
    _ = (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e * 1 := (mul_one _).symm
    _ ≤ base e w := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) w.length]) nonneg

theorem pow_eq (e : ℝ) (w : Word) (C : ℕ) : base e w ^ C = satTimeBound C e w := by
  let q := ((threeSATSize w : ℝ) + 1) ^ e
  have power : ((2 : ℝ) ^ q) ^ C = (2 : ℝ) ^ ((C : ℝ) * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm q]
  simp only [base, satTimeBound, mul_pow, ← power, q]

theorem smaller {e : ℝ} {a b : Word → ℝ} (h : Bounded e b) (le : ∀ w, a w ≤ b w) :
    Bounded e a := by
  obtain ⟨C, bound⟩ := h
  exact ⟨C, fun w => (le w).trans (bound w)⟩

theorem const {e : ℝ} (nonnegative : 0 ≤ e) (k : ℕ) : Bounded e (fun _ => (k : ℝ)) := by
  refine ⟨k, fun w => ?_⟩
  have le2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  exact le2.trans (pow_le_pow_left₀ (by norm_num) (two_le_base nonnegative w) _)

theorem length {e : ℝ} (nonnegative : 0 ≤ e) : Bounded e (fun w => (w.length : ℝ)) := by
  refine ⟨1, fun w => ?_⟩
  have rate : 1 ≤ (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e :=
    Real.one_le_rpow (by norm_num) ((exponent_one nonnegative w).trans' (by norm_num))
  rw [pow_one, base]
  calc
    _ ≤ (w.length : ℝ) + 1 := by norm_num
    _ ≤ _ := le_mul_of_one_le_left (by positivity) rate

theorem add {e : ℝ} (nonnegative : 0 ≤ e) {a b : Word → ℝ}
    (ha : Bounded e a) (hb : Bounded e b) : Bounded e (fun w => a w + b w) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  let K := max A B
  refine ⟨K + 1, fun w => ?_⟩
  have two := two_le_base nonnegative w
  have one : 1 ≤ base e w := by linarith
  have left := (ha w).trans (pow_le_pow_right₀ one (le_max_left A B))
  have right := (hb w).trans (pow_le_pow_right₀ one (le_max_right A B))
  rw [pow_succ]
  calc
    _ ≤ base e w ^ K + base e w ^ K := add_le_add left right
    _ = base e w ^ K * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left two (pow_nonneg (by linarith) _)

theorem mul {e : ℝ} (nonnegative : 0 ≤ e) {a b : Word → ℝ} (bNonnegative : ∀ w, 0 ≤ b w)
    (ha : Bounded e a) (hb : Bounded e b) : Bounded e (fun w => a w * b w) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  refine ⟨A+B, fun w => ?_⟩
  have pos := two_le_base nonnegative w
  rw [pow_add]
  exact mul_le_mul (ha w) (hb w) (bNonnegative w) (pow_nonneg (by linarith) _)

theorem pow {e : ℝ} (nonnegative : 0 ≤ e) {a : Word → ℝ} (an : ∀ w, 0 ≤ a w)
    (bound : Bounded e a) (k : ℕ) : Bounded e (fun w => a w ^ k) := by
  obtain ⟨C,bound⟩ := bound
  refine ⟨C*k, fun w => ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (an w) (bound w) k

theorem polynomial {e : ℝ} (nonnegative : 0 ≤ e) (p : Polynomial ℕ) {n : Word → ℕ}
    (bounded : Bounded e (fun w => (n w : ℝ))) : Bounded e (fun w => ((p.eval (n w) : ℕ) : ℝ)) := by
  obtain ⟨k, bounds⟩ := SearchBound.poly_power p
  have sum : Bounded e (fun w => (n w : ℝ) + 2) := add nonnegative bounded (const nonnegative 2)
  apply smaller (pow nonnegative (by intro w; positivity) sum k)
  intro w
  exact_mod_cast bounds (n w)

theorem exponent {e : ℝ} {z : Word → ℝ} (K : ℕ)
    (bound : ∀ w, z w ≤ (K : ℝ) * ((threeSATSize w : ℝ) + 1) ^ e) :
    Bounded e (fun w => (2 : ℝ) ^ z w) := by
  refine ⟨K, fun w => ?_⟩
  have first := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (bound w)
  refine first.trans ?_
  rw [pow_eq, satTimeBound]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (show (1 : ℝ) ≤ (w.length : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) w.length]))

theorem scaled_power {e : ℝ} (nonnegative : 0 ≤ e) (small : e ≤ 1)
    {κ x y : ℝ} (κOne : 1 ≤ κ) (xNonnegative : 0 ≤ x) (yNonnegative : 0 ≤ y)
    (bounded : x ≤ κ * y) : x ^ e ≤ κ * y ^ e := by
  have κNonnegative : 0 ≤ κ := by linarith
  calc
    _ ≤ (κ * y) ^ e := Real.rpow_le_rpow xNonnegative bounded nonnegative
    _ = κ ^ e * y ^ e := Real.mul_rpow κNonnegative yNonnegative
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg yNonnegative _)
      simpa using Real.rpow_le_rpow_of_exponent_le κOne small

end RSGPaper.TimeEnvelope

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticPaddingBounds

open RSGRecognition
open TimeEnvelope
open QuarticPaddingMachine
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

variable {e : ℝ}

theorem powers (rate : 0 ≤ e) (count : Word → Word) (K : ℕ)
    (good : ∀ w, ((count w).length : ℝ) ≤ (K : ℝ)*((threeSATSize w : ℝ)+1)^e) :
    Bounded e (fun w => (((2 : ℕ)^(count w).length : ℕ) : ℝ)) := by
  have h := TimeEnvelope.exponent K good
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Real.rpow_natCast] using h

theorem count_bounded (count : Word → Word)
    (big : Bounded e (fun w => (((2 : ℕ)^(count w).length : ℕ) : ℝ))) :
    Bounded e (fun w => ((count w).length : ℝ)) :=
  smaller big (fun w => by exact_mod_cast (Nat.lt_two_pow_self (n := (count w).length)).le)

private theorem multiply_constant (rate : 0 ≤ e) (k : ℕ) {a : Word → ℝ}
    (nonneg : ∀ w, 0 ≤ a w) (bounded : Bounded e a) : Bounded e (fun w => (k : ℝ)*a w) :=
  TimeEnvelope.mul rate nonneg (TimeEnvelope.const rate k) bounded

theorem memory_bounded (rate : 0 ≤ e) (count : Word → Word)
    (big : Bounded e (fun w => (((2 : ℕ)^(count w).length : ℕ) : ℝ))) :
    Bounded e (fun w => (storage (count w) w : ℝ)) := by
  have first := multiply_constant rate 6 (by intro w; positivity) (count_bounded count big)
  have original := multiply_constant rate 6 (by intro w; positivity) (TimeEnvelope.length rate)
  have padded := multiply_constant rate 3 (by intro w; positivity) big
  have result := TimeEnvelope.add rate (TimeEnvelope.add rate (TimeEnvelope.add rate first original) padded)
    (TimeEnvelope.const rate 2)
  simpa [storage,Nat.cast_add,Nat.cast_mul] using result

theorem time_bounded (rate : 0 ≤ e) (count : Word → Word)
    (big : Bounded e (fun w => (((2 : ℕ)^(count w).length : ℕ) : ℝ))) :
    Bounded e (fun w => (time (count w) w : ℝ)) := by
  let q : Polynomial ℕ := program.time+2*program.sizeBound+3
  have memBound := memory_bounded rate count big
  have evalBound := TimeEnvelope.polynomial rate q memBound
  have passes := TimeEnvelope.add rate (count_bounded count big) (TimeEnvelope.const rate 1)
  have full := TimeEnvelope.mul rate (by intro w; positivity) passes evalBound
  simpa [time,q,PolyProgram.passTime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Nat.cast_add,Nat.cast_mul] using full

end RSGPaper.QuarticPaddingBounds

end

section

set_option autoImplicit false

namespace RSGPaper.SATNormalize

open RSGRecognition
open OAI.MetricKMedian.Binary.Automatic

theorem reject_unsatisfiable : ¬ Satisfiable reject := by
  rintro ⟨f, truth⟩
  obtain ⟨_, no⟩ := truth (unit false) (by simp [reject])
  obtain ⟨_, yes⟩ := truth (unit true) (by simp [reject])
  exact Bool.false_ne_true (no.symm.trans yes)

theorem size_of_formula (φ : Formula) : threeSATSize (formulaWord φ) = formulaSize φ := by
  classical
  unfold threeSATSize
  split
  · rename_i member
    exact congrArg formulaSize (FormulaEncoding.formulaWord_injective member.choose_spec).symm
  · rename_i absent
    exact (absent ⟨φ,rfl⟩).elim

theorem normalize_spec (w : Word) :
    ∃ φ : Formula, normalize w = formulaWord φ ∧ (threeSAT w ↔ Satisfiable φ) ∧
      formulaSize φ ≤ threeSATSize w + formulaSize reject ∧
      (normalize w).length ≤ w.length + (formulaWord reject).length := by
  by_cases valid : VIGSATParser.canonical w = true
  · let φ := VIGSATParser.toFormula (VIGSATParser.parse w)
    have word : w = formulaWord φ :=
      (beq_iff_eq.mp valid).symm.trans (VIGSATParser.renderFormula_eq _)
    refine ⟨φ, (if_pos valid).trans word, ?_, ?_, ?_⟩
    · rw [VIGSATParser.threeSAT_iff_canonical, valid]
      simp [φ]
    · rw [word, size_of_formula]
      exact Nat.le_add_right _ _
    · rw [normalize, if_pos valid]
      exact Nat.le_add_right _ _
  · refine ⟨reject, if_neg valid, ?_, Nat.le_add_left _ _, ?_⟩
    · rw [VIGSATParser.threeSAT_iff_canonical]
      simp [valid, reject_unsatisfiable]
    · rw [normalize, if_neg valid]
      exact Nat.le_add_left _ _

end RSGPaper.SATNormalize

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATWidth

open RSGRecognition
open QuarticOccurrences
open QuarticChannelLayout

theorem least (φ : Formula) (d : ℕ) (wide : 3 ≤ d) (room : 3*φ.length ≤ d^4) : side φ ≤ d :=
  Nat.find_min' (side_exists φ) ⟨wide,room⟩

theorem before (φ : Formula) {d : ℕ} (small : d < side φ) : ¬(3 ≤ d ∧ 3*φ.length ≤ d^4) :=
  Nat.find_min (side_exists φ) small

theorem width_pow (φ : Formula) : (side φ)^4 ≤ 81*(formulaSize φ+1) := by
  have length : φ.length ≤ formulaSize φ := Nat.le_add_left _ _
  obtain ⟨large,full⟩ := enough φ
  by_cases tiny : side φ = 3
  · rw [tiny]
    omega
  · have prior : side φ-1 < side φ := by omega
    have small : (side φ-1)^4 < 3*φ.length := by
      have fail := Nat.find_min (side_exists φ) prior
      apply Nat.lt_of_not_ge
      intro would_fit
      exact fail ⟨by omega,would_fit⟩
    calc
      (side φ)^4 ≤ (2*(side φ-1))^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*(side φ-1)^4 := by rw [mul_pow]; rfl
      _ ≤ 81*(formulaSize φ+1) := by omega

private theorem fourth_root_pow (x : ℝ) (nonneg : 0 ≤ x) : (x^4)^(1/4:ℝ) = x := by
  rw [← Real.rpow_natCast,← Real.rpow_mul nonneg]
  norm_num

theorem width_rpow (φ : Formula) :
    (side φ : ℝ) ≤ 3*((formulaSize φ : ℝ)+1)^(1/4:ℝ) := by
  have power : (side φ : ℝ)^4 ≤ (3:ℝ)^4*((formulaSize φ : ℝ)+1) := by
    norm_num
    exact_mod_cast width_pow φ
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (side φ : ℝ)^4) power (by norm_num : (0:ℝ) ≤ 1/4)
  rw [fourth_root_pow _ (by positivity),Real.mul_rpow (by positivity) (by positivity),
    fourth_root_pow _ (by norm_num)] at h
  exact h

end RSGPaper.QuarticSATWidth

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticPaddingInput

open RSGRecognition
open QuarticSATWidth
open QuarticPaddingMachine
open VIGSATParser
open EIGNumericRuntime
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

theorem search_length (cs : Clauses) : (searchFuel cs).length = 4*(cs.length+1) := by
  simp [searchFuel,scaleTwo_length]

theorem side_bound (cs : Clauses) : side (toFormula cs) < (searchFuel cs).length := by
  let m := cs.length
  let d := 3*m+3
  have length : (toFormula cs).length = m := by simp [toFormula,m]
  have power : 3*(toFormula cs).length ≤ d^4 := by
    rw [length]
    calc
      _ ≤ d := by unfold d; omega
      _ = d^1 := (pow_one d).symm
      _ ≤ d^4 := Nat.pow_le_pow_right (by unfold d; omega) (by decide)
  have choose_le := least (toFormula cs) d (by unfold d; omega) power
  rw [search_length]
  unfold d m at choose_le
  omega

theorem chosen_correct (cs : Clauses) : chosen cs = side (toFormula cs) := by
  unfold chosen
  apply (List.findIdx_eq (by simpa using side_bound cs)).mpr
  have length : (toFormula cs).length = cs.length := by simp [toFormula]
  constructor
  · simp only [List.getElem_range,accepts,Bool.and_eq_true,decide_eq_true_eq]
    simpa only [length] using enough (toFormula cs)
  · intro j less
    have below := before (toFormula cs) less
    simp only [List.getElem_range,accepts,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
    rw [length] at below
    exact fun h₁ h₂ => below ⟨h₁,h₂⟩

theorem tokens_length (cs : Clauses) : (tokens cs).length = 2^20*(side (toFormula cs)+1) := by
  simp only [tokens,scaleTwo_length,List.length_cons,List.length_take,chosen_correct]
  rw [Nat.min_eq_left (side_bound cs).le]

theorem formula_tokens (φ : Formula) : (tokens (parse (formulaWord φ))).length = 2^20*(side φ+1) := by
  rw [tokens_length]
  have rendering : renderFormula (fromFormula φ) = formulaWord φ := by simp [renderFormula_eq]
  rw [← rendering,parse_render,toFormula_fromFormula]

end RSGPaper.QuarticPaddingInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticPaddingPipeline

open RSGRecognition
open QuarticPaddingMachine
open QuarticPaddingInput
open QuarticPaddingBounds
open QuarticSATWidth
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private theorem rate : (0 : ℝ) ≤ 1/4 := by norm_num

attribute [local irreducible] formulaSize threeSATSize

theorem count_exponent (w : Word) :
    ((count w).length : ℝ) ≤
      ((2^22 * (formulaSize SATNormalize.reject+1) : ℕ) : ℝ) * ((threeSATSize w : ℝ)+1)^(1/4:ℝ) := by
  obtain ⟨φ,normalized,_,size,_⟩ := SATNormalize.normalize_spec w
  have countLength : (count w).length = 2^20*(side φ+1) := by unfold count; rw [normalized,formula_tokens]
  have one : 1 ≤ ((formulaSize φ : ℝ)+1)^(1/4:ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (formulaSize φ)]) rate
  have sideBound : (side φ : ℝ)+1 ≤ 4*((formulaSize φ : ℝ)+1)^(1/4:ℝ) := by
    linarith [width_rpow φ]
  let cap := formulaSize SATNormalize.reject+1
  have capPos : 1 ≤ cap := Nat.succ_le_succ (Nat.zero_le (formulaSize SATNormalize.reject))
  have κone : (1 : ℝ) ≤ (cap : ℝ) := by exact_mod_cast capPos
  have sizeBound : formulaSize φ+1 ≤ cap*(threeSATSize w+1) := by
    have room : threeSATSize w ≤ cap*threeSATSize w := by
      simpa only [one_mul] using Nat.mul_le_mul_right (threeSATSize w) capPos
    calc
      _ ≤ threeSATSize w + formulaSize SATNormalize.reject + 1 := Nat.add_le_add_right size 1
      _ = threeSATSize w + cap := by unfold cap; omega
      _ ≤ cap*(threeSATSize w+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        exact Nat.add_le_add_right room _
  have natLeft : (0 : ℝ) ≤ (formulaSize φ : ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have natRight : (0 : ℝ) ≤ (threeSATSize w : ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have castSize : ((formulaSize φ+1 : ℕ) : ℝ) ≤ ((cap*(threeSATSize w+1) : ℕ) : ℝ) := Nat.cast_le.mpr sizeBound
  push_cast at castSize
  have normalizedBound := TimeEnvelope.scaled_power rate (by norm_num : (1/4 : ℝ) ≤ 1)
    κone natLeft natRight castSize
  have left : ((2^20*(side φ+1) : ℕ) : ℝ) = (2 : ℝ)^20*((side φ : ℝ)+1) := by
    push_cast
    norm_num
  have right : ((2^22*(formulaSize SATNormalize.reject+1) : ℕ) : ℝ) = (2 : ℝ)^22*(cap : ℝ) := by
    change ((2^22*cap : ℕ) : ℝ) = (2 : ℝ)^22*(cap : ℝ)
    push_cast
    norm_num
  rw [countLength,left,right]
  calc
    _ ≤ (2 : ℝ)^20*(4*((formulaSize φ : ℝ)+1)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left sideBound (by positivity)
    _ = (2 : ℝ)^22*((formulaSize φ : ℝ)+1)^(1/4:ℝ) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left normalizedBound (by positivity : 0 ≤ (2 : ℝ)^22)
      simpa only [mul_assoc] using h

theorem padding_bound :
    TimeEnvelope.Bounded (1/4:ℝ) (fun w => (((2 : ℕ)^(count w).length : ℕ) : ℝ)) :=
  powers rate count (2^22*(formulaSize SATNormalize.reject+1)) count_exponent

noncomputable def preparation :
    TimedMachine.Program id inputEncoder id (fun w => prepCode.time.eval w.length) :=
  ⟨prepCode.machine,prepCode.outputs⟩

theorem preparation_bound : TimeEnvelope.Bounded (1/4:ℝ)
    (fun w => ((prepCode.time.eval w.length : ℕ) : ℝ)) :=
  TimeEnvelope.polynomial rate _ (TimeEnvelope.length rate)

theorem input_bound : TimeEnvelope.Bounded (1/4:ℝ)
    (fun w => ((inputEncoder w).length : ℝ)) := by
  have run (w : Word) := TimedMachine.runsWithin preparation w
  unfold inputEncoder
  apply TimeEnvelope.smaller (TimeEnvelope.add rate (TimeEnvelope.length rate)
    (TimeEnvelope.mul rate (by intro; positivity) preparation_bound
      (TimeEnvelope.const rate (TimedMachine.aux preparation).tm.growth)))
  intro w
  exact ExactTM2Compose.output_length (run w)

theorem construction_bound_proved : TimeEnvelope.Bounded (1/4:ℝ)
    (fun w => ((prepCode.time.eval w.length + (2*(inputEncoder w).length+2) + time (count w) w : ℕ) : ℝ)) := by
  have copyBound := TimeEnvelope.add rate
    (TimeEnvelope.mul rate (by intro; positivity) (TimeEnvelope.const rate 2) input_bound)
    (TimeEnvelope.const rate 2)
  have bound := TimeEnvelope.add rate (TimeEnvelope.add rate preparation_bound copyBound)
    (time_bounded rate count padding_bound)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using bound

end RSGPaper.QuarticPaddingPipeline

end

theorem solution :
RSGPaper.TimeEnvelope.Bounded (1 / 4) fun (w : RSGRecognition.Word) =>
  ↑(Polynomial.eval (List.length w) RSGPaper.QuarticPaddingPipeline.prepCode.time +
        (2 * List.length (RSGPaper.QuarticPaddingPipeline.inputEncoder w) + 2) +
      RSGPaper.QuarticPaddingMachine.time (RSGPaper.QuarticPaddingPipeline.count w) w) := by
  exact RSGPaper.QuarticPaddingPipeline.construction_bound_proved
#print axioms solution
