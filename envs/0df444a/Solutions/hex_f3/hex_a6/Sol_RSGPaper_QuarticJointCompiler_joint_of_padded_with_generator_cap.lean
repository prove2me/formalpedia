-- Prove2me | solution 1 for RSGPaper.QuarticJointCompiler.joint_of_padded_with_generator_cap
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T21:12:35.998232+00:00
-- url     : https://prove2.me/submissions/62d9a2be-a2b0-4586-a29a-32ceee015b30

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Theorems.hex_09.hex_fd.Thm_RSGPaper_QuarticEffectiveExport_verified_with_generator_cap
import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_e6.hex_39.Thm_RSGPaper_QuarticPaddingPipeline_construction_bound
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib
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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Algebra.Group.Subgroup.Map
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel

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

set_option autoImplicit false

namespace RSGPaper.ChartTime

open RSGRecognition

theorem monotone {β : Type} {out : β → Word} {M : Turing.TM2ComputableAux Bool Bool}
    {f : Word → β} {w : Word} {T U : ℝ} (h : RunsWithin out M f w T) (le : T ≤ U) :
    RunsWithin out M f w U := by
  obtain ⟨m, bound, finish⟩ := h
  exact ⟨m, bound.trans le, finish⟩

end RSGPaper.ChartTime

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
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticOccurrences

open RSGRecognition

theorem unique_successor {φ : Formula} {p q r : Occurrence φ}
    (hq : Linked p q) (hr : Linked p r) : q = r := by
  rcases lt_trichotomy (address q) (address r) with less | equal | greater
  · exact (hr.2.2 q hq.1 less hq.2.1.symm).elim
  · exact address_injective φ equal
  · exact (hq.2.2 r hr.1 greater hr.2.1.symm).elim

theorem unique_predecessor {φ : Formula} {p q r : Occurrence φ}
    (hp : Linked p r) (hq : Linked q r) : p = q := by
  rcases lt_trichotomy (address p) (address q) with less | equal | greater
  · exact (hp.2.2 q less hq.1 (hq.2.1.trans hp.2.1.symm)).elim
  · exact address_injective φ equal
  · exact (hq.2.2 p greater hp.1 (hp.2.1.trans hq.2.1.symm)).elim

theorem agrees_on_variable {φ : Formula} (b : Occurrence φ → Bool)
    (relations : ∀ p q, Linked p q → b p = b q) :
    ∀ p q : Occurrence φ, (literal p).1 = (literal q).1 → b p = b q := by
  classical
  have ascending (n : ℕ) : ∀ p q : Occurrence φ, address p < address q →
      address q - address p = n → (literal p).1 = (literal q).1 → b p = b q := by
    induction n using Nat.strongRecOn with
    | ind n earlier =>
      intro p q order size label
      by_cases link : Linked p q
      · exact relations p q link
      · have middle : ∃ r : Occurrence φ,
            address p < address r ∧ address r < address q ∧ (literal r).1 = (literal p).1 := by
          by_contra nowhere
          apply link
          exact ⟨order,label,fun r low high eq => nowhere ⟨r,low,high,eq⟩⟩
        obtain ⟨r,low,high,eq⟩ := middle
        exact (earlier _ (by omega) p r low rfl eq.symm).trans
          (earlier _ (by omega) r q high rfl (eq.trans label))
  intro p q label
  rcases lt_trichotomy (address p) (address q) with low | equal | high
  · exact ascending _ p q low rfl label
  · rw [address_injective φ equal]
  · exact (ascending _ q p high rfl label.symm).symm

def ExpandedSatisfiable (φ : Formula) : Prop :=
  ∃ b : Occurrence φ → Bool,
    (∀ i : Fin φ.length, ∃ j : Fin 3, b (i,j) = (literal (i,j)).2) ∧
    ∀ p q, Linked p q → b p = b q

theorem expanded_iff (φ : Formula) : ExpandedSatisfiable φ ↔ Satisfiable φ := by
  classical
  constructor
  · rintro ⟨b,clauses,relations⟩
    let a (v : ℕ) := if h : ∃ p : Occurrence φ, (literal p).1 = v then b h.choose else false
    have values (p : Occurrence φ) : a (literal p).1 = b p := by
      unfold a
      split
      · rename_i choice
        exact agrees_on_variable b relations _ _ choice.choose_spec
      · rename_i none
        exact (none ⟨p,rfl⟩).elim
    refine ⟨a,?_⟩
    intro c present
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp present
    subst c
    obtain ⟨j,yes⟩ := clauses i
    exact ⟨j,(values (i,j)).trans yes⟩
  · rintro ⟨a,clauses⟩
    refine ⟨fun p => a (literal p).1, fun i => clauses (φ.get i) (List.get_mem φ i), ?_⟩
    exact fun p q edge => congrArg a edge.2.1

noncomputable def neighbors (φ : Formula) (p : Occurrence φ) : Finset (Occurrence φ) := by
  classical
  exact Finset.univ.filter ((conflict φ).Adj p)

theorem degree_bound (φ : Formula) (p : Occurrence φ) :
    (neighbors φ p).card ≤ 4 := by
  classical
  let clause := (Finset.univ.erase p.2).map
    (⟨fun i : Fin 3 => (p.1,i),fun _ _ h => congrArg Prod.snd h⟩ : Fin 3 ↪ Occurrence φ)
  let after := Finset.univ.filter (Linked p)
  let before := Finset.univ.filter (fun q => Linked q p)
  have clauseSize : clause.card = 2 := by
    simp [clause]
  have afterSize : after.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro q r hq hr
    exact unique_successor (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hr).2
  have beforeSize : before.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro q r hq hr
    exact unique_predecessor (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hr).2
  have sub : neighbors φ p ⊆ (clause ∪ after) ∪ before := by
    intro q h
    have edge : (conflict φ).Adj p q := (Finset.mem_filter.mp h).2
    rcases edge with ⟨ne,same | forward | backward⟩
    · apply Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      apply Finset.mem_map.mpr
      have neq : q.2 ≠ p.2 := fun equal => ne (Prod.ext same equal.symm)
      exact ⟨q.2,Finset.mem_erase.mpr ⟨neq,Finset.mem_univ _⟩,Prod.ext same rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,forward⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,backward⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have unionBound := Finset.card_union_le clause after
  omega

end RSGPaper.QuarticOccurrences

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveColoring

open RSGRecognition
open QuarticOccurrences

theorem occurrences_nodup (φ : Formula) : (occurrences φ).Nodup :=
  List.nodup_ofFn.mpr finProdFinEquiv.symm.injective

theorem links_mem {φ : Formula} (p q : Occurrence φ) : (p,q) ∈ links φ ↔ Linked p q := by
  constructor
  · intro listed
    obtain ⟨r,_,thence⟩ := List.mem_flatMap.mp listed
    obtain ⟨s,mem,matched⟩ := List.mem_map.mp thence
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj matched
    exact (linkedBit_true r s).mp (List.mem_filter.mp mem).2
  · intro linked
    exact List.mem_flatMap.mpr ⟨p,mem_occurrences p,List.mem_map.mpr
      ⟨q,List.mem_filter.mpr ⟨mem_occurrences q,(linkedBit_true p q).mpr linked⟩,rfl⟩⟩

section Greedy

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {q : ℕ} (positive : 0 < q)

theorem pick_unused (colors : List (Fin q)) (small : colors.toFinset.card < q) :
    pick positive colors ∉ colors := by
  have bound : colors.toFinset.card < (Finset.univ : Finset (Fin q)).card := by simpa using small
  obtain ⟨i,_,unused⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  unfold pick
  cases hr : (List.finRange q).find? (fun j => !(colors.contains j)) with
  | some j => simpa using List.find?_some hr
  | none =>
    have h := List.find?_eq_none.mp hr i (List.mem_finRange i)
    exact (unused (List.mem_toFinset.mpr (by simpa using h))).elim

theorem paint_proper (near : V → Finset V) (neighbor : ∀ u v, v ∈ near u ↔ G.Adj u v)
    (degree : ∀ u, (near u).card < q) (l : List V) (nodup : l.Nodup) :
    ∀ u ∈ l, ∀ v ∈ l, G.Adj u v → paint G positive l u ≠ paint G positive l v := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp nodup
    let f := paint G positive xs
    let seen := used G x xs f
    have sub : seen.toFinset ⊆ (near x).image f := by
      intro a ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      have edge := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
      exact Finset.mem_image_of_mem _ ((neighbor _ _).mpr edge)
    have size : seen.toFinset.card < q :=
      (Finset.card_le_card sub).trans_lt (Finset.card_image_le.trans_lt (degree x))
    have avoids (v : V) (mem : v ∈ xs) (edge : G.Adj x v) : pick positive seen ≠ f v := by
      intro eq
      apply pick_unused positive seen size
      rw [eq]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true edge⟩)
    have distinct (v : V) (mem : v ∈ xs) : v ≠ x := fun eq => fresh (eq ▸ mem)
    intro u uu v vv edge
    change Function.update f x (pick positive seen) u ≠ Function.update f x (pick positive seen) v
    rcases List.mem_cons.mp uu with rfl | hu <;> rcases List.mem_cons.mp vv with rfl | hv
    · exact (G.irrefl edge).elim
    · rw [Function.update_self,Function.update_of_ne (distinct v hv)]
      exact avoids v hv edge
    · rw [Function.update_of_ne (distinct u hu),Function.update_self]
      exact (avoids u hu (G.adj_symm edge)).symm
    · rw [Function.update_of_ne (distinct u hu),Function.update_of_ne (distinct v hv)]
      exact ih once u hu v hv edge

end Greedy

theorem occurrenceColor_proper (φ : Formula) {u v : Occurrence φ} (edge : (conflict φ).Adj u v) :
    occurrenceColor φ u ≠ occurrenceColor φ v := by
  let _ := conflictDecidable φ
  exact paint_proper (conflict φ) (by decide) (neighbors φ) (fun u v => by simp [neighbors])
    (fun u => (degree_bound φ u).trans_lt (by decide)) (occurrences φ) (occurrences_nodup φ)
    u (mem_occurrences u) v (mem_occurrences v) edge

end RSGPaper.QuarticEffectiveColoring

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticCanonicalResidual
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

abbrev VertexAt (side : ℕ) := Vertex (fun _ => posWidth side) (fun _ => labWidth side)

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticGraphSize

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticChannelLayout

theorem sum_width (n : ℕ) : (∑ i : Factor, width (fun _ => n) i) = 14*n+2 := by
  rw [Fintype.sum_sum_type]
  simp [width, Finset.sum_const, Fintype.card_prod]

theorem cube_card (n : ℕ) : Fintype.card (Pos n) = 2^n := by
  simp only [Pos,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem product_order (d r : ℕ) :
    Fintype.card (Vertex (fun _ => d) (fun _ => r)) = 2^(14*(d+r)+4) := by
  rw [Fintype.card_congr (chart (fun _ => d) (fun _ => r)).coord]
  change Fintype.card (Pos (∑ i : Factor, width (fun _ => d) i) ×
    Pos (∑ i : Factor, width (fun _ => r) i)) = _
  rw [Fintype.card_prod,cube_card,cube_card,← pow_add,sum_width,sum_width]
  congr 1
  omega

theorem order_from_side (side : ℕ) : Fintype.card (Vertex
    (fun _ => positionWidth (firstWidth side)) (fun _ => labelWidth (dataWidth side) (firstWidth side))) =
    2^coloredExponent side := by
  rw [product_order]
  congr 1
  unfold labelWidth positionWidth firstWidth nativeWidth fieldWidth coloredExponent
  omega

theorem colored_exponent_bound (side : ℕ) : coloredExponent side ≤ 12200*(side+1) := by
  unfold coloredExponent dataWidth
  omega

end RSGPaper.QuarticGraphSize

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem graph_order (side : ℕ) :
    Fintype.card (ColorRemovalGraph.Vertex (VertexAt side) (labelDimension side)) =
      2^(17*coloredExponent side+1) := by
  change Fintype.card (VertexAt side × (Bool × Pos (labelDimension side))) = _
  rw [Fintype.card_prod,order_from_side,Fintype.card_prod,Fintype.card_bool,QuarticGraphSize.cube_card]
  have middle : 2*(2 : ℕ)^labelDimension side = 2^(1+labelDimension side) := by
    rw [pow_add,pow_one]
  rw [middle,← pow_add]
  apply congrArg (fun e : ℕ => (2 : ℕ)^e)
  change coloredExponent side + (1+16*coloredExponent side) = 17*coloredExponent side+1
  omega

end RSGPaper.QuarticGraphReduction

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
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticSATClauses

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)

variable {φ : Formula}

theorem link_mem (p q : Occurrence φ) : (p,q) ∈ linkList φ ↔ Linked p q :=
  QuarticEffectiveColoring.links_mem p q

def good (b : Occurrence φ → Bool) (l : ExpandedClause φ) : Prop := ∃ x ∈ l, b x.1 = !x.2

theorem good_original (b : Occurrence φ → Bool) (i : Fin φ.length) :
    good b (original φ i) ↔ ∃ j : Fin 3, b (i,j) = (literal (i,j)).2 := by
  constructor
  · rintro ⟨x,h,eq⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨j,by simpa using eq⟩
  · rintro ⟨j,h⟩
    exact ⟨((i,j),!(literal (i,j)).2),List.mem_ofFn.mpr ⟨j,rfl⟩,by simpa using h⟩

theorem good_both_links (b : Occurrence φ → Bool) (p q : Occurrence φ) :
    (∀ l ∈ equalize p q, good b l) ↔ b p = b q := by
  have test : (∀ u v : Bool,
      ((u = false ∨ v = true) ∧ (u = true ∨ v = false)) ↔ u = v) := by decide
  have left : good b ([(p,true),(q,false)] : ExpandedClause φ) ↔ b p = false ∨ b q = true := by
    simp [good]
  have right : good b ([(p,false),(q,true)] : ExpandedClause φ) ↔ b p = true ∨ b q = false := by
    simp [good]
  rw [← test (b p) (b q),← left,← right]
  unfold equalize
  simp

theorem expanded_clauses (φ : Formula) : (∃ b : Occurrence φ → Bool, ∀ l ∈ allClauses φ, good b l) ↔
    ExpandedSatisfiable φ := by
  constructor
  · rintro ⟨b,good_all⟩
    refine ⟨b,fun i => (good_original b i).mp (good_all _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))),
      fun p q connected => ?_⟩
    apply (good_both_links b p q).mp
    intro l present
    apply good_all
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨(p,q),(link_mem p q).mpr connected,present⟩
  · rintro ⟨b,originals,links⟩
    refine ⟨b,fun l present => ?_⟩
    rcases List.mem_append.mp present with initial | next
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp initial
      exact (good_original b i).mpr (originals i)
    · obtain ⟨⟨p,q⟩,inside,listed⟩ := List.mem_flatMap.mp next
      exact (good_both_links b p q).mpr (links p q ((link_mem p q).mp inside)) l listed

theorem color_proper (φ : Formula) {p q : Occurrence φ} (edge : (conflict φ).Adj p q) :
    color φ p ≠ color φ q := by
  intro same
  have code := congrArg (fun j : Channel => j.val) same
  exact QuarticEffectiveColoring.occurrenceColor_proper φ edge (Fin.ext code)

theorem color_distinct (l : ExpandedClause φ) (belongs : l ∈ allClauses φ) :
    (l.map fun x => color φ x.1).Nodup := by
  rcases List.mem_append.mp belongs with initial | later
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp initial
    unfold original
    rw [List.map_ofFn]
    apply List.nodup_ofFn.mpr
    intro p q equal
    by_contra ne
    have distinct : ((i,p) : Occurrence φ) ≠ (i,q) := fun h => ne (congrArg Prod.snd h)
    exact color_proper φ ⟨distinct,Or.inl rfl⟩ equal
  · obtain ⟨⟨p,q⟩,inside,selected⟩ := List.mem_flatMap.mp later
    have linked := (link_mem p q).mp inside
    have distinct : p ≠ q := fun eq => (lt_irrefl _) (eq ▸ linked.1)
    have unlike := color_proper φ ⟨distinct,Or.inr (Or.inl linked)⟩
    have shape : l = [(p,true),(q,false)] ∨ l = [(p,false),(q,true)] := by
      simpa [equalize] using selected
    rcases shape with rfl|rfl <;> simp [unlike]

end RSGPaper.QuarticSATClauses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATEncoding

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticSATClauses
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)
open QuarticGuardTable (Clause)
open QuarticCanonicalWitness (NonemptyClauses)
open QuarticSufficiency (Satisfies)
open QuarticUncoloredChart (boolBit)

variable {φ : Formula}

theorem lookup_sound (l : ExpandedClause φ) (j : Channel) (s : Slot (side φ)) (negative : Bool)
    (seen : lookup φ j l = some (s,negative)) :
    ∃ x ∈ l, color φ x.1 = j ∧ slots φ x.1 = s ∧ x.2 = negative := by
  induction l with
  | nil => simp [lookup] at seen
  | cons x ys ih =>
    unfold lookup at seen
    split at seen
    · rename_i eq
      have read := Prod.mk.inj (Option.some.inj seen)
      exact ⟨x,List.mem_cons_self,eq,read.1,read.2⟩
    · obtain ⟨z,mem,reads⟩ := ih seen
      exact ⟨z,List.mem_cons_of_mem _ mem,reads⟩

theorem lookup_complete (l : ExpandedClause φ) (nodup : (l.map fun x => color φ x.1).Nodup)
    (x : ExpandedLiteral φ) (mem : x ∈ l) :
    lookup φ (color φ x.1) l = some (slots φ x.1,x.2) := by
  induction l with
  | nil => simp at mem
  | cons h ys ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · simp [lookup]
    · obtain ⟨head,tail⟩ := List.nodup_cons.mp nodup
      have different : color φ h.1 ≠ color φ x.1 := by
        intro eq
        apply head
        change color φ h.1 ∈ ys.map (fun y => color φ y.1)
        rw [eq]
        exact List.mem_map_of_mem rest
      simp [lookup,different,ih tail rest]

theorem is_nonempty (l : ExpandedClause φ) (listed : l ∈ allClauses φ) : ∃ x ∈ l, True := by
  rcases List.mem_append.mp listed with primary | links
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp primary
    let j : Fin 3 := 0
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,trivial⟩
  · obtain ⟨⟨p,q⟩,_,occurs⟩ := List.mem_flatMap.mp links
    have shape : l = [(p,true),(q,false)] ∨ l = [(p,false),(q,true)] := by
      simpa [equalize] using occurs
    rcases shape with rfl|rfl
    · exact ⟨(p,true),List.mem_cons_self,trivial⟩
    · exact ⟨(p,false),List.mem_cons_self,trivial⟩

theorem nonempty_clauses (φ : Formula) : NonemptyClauses (clauses φ) := by
  intro c listed
  obtain ⟨l,inside,rfl⟩ := List.mem_map.mp listed
  obtain ⟨x,in_cl, _⟩ := is_nonempty l inside
  exact ⟨color φ x.1,slots φ x.1,x.2,lookup_complete l (color_distinct l inside) x in_cl⟩

theorem bit_literal (b : Bit) (negative : Bool) :
    b + (if negative then 1 else 0) = 1 ↔ boolBit.symm b = !negative := by
  revert b negative
  decide

def assignment (φ : Formula) (w : Channel → Slot (side φ) → Bit) (x : Occurrence φ) : Bool :=
  boolBit.symm (w (color φ x) (slots φ x))

theorem assignment_correct (φ : Formula) (w : Channel → Slot (side φ) → Bit) :
    Satisfies (clauses φ) w ↔ ∀ l ∈ allClauses φ, good (assignment φ w) l := by
  constructor
  · intro sat l inside
    obtain ⟨j,s,negative,both,one⟩ := sat _ (List.mem_map_of_mem (f := guardClause φ) inside)
    obtain ⟨x,present,j_val,s_val,neg_val⟩ := lookup_sound l j s negative both
    refine ⟨x,present,(bit_literal _ _).mp ?_⟩
    rwa [j_val,s_val,neg_val]
  · intro meets c listed
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp listed
    obtain ⟨x,present,one⟩ := meets l inside
    exact ⟨color φ x.1,slots φ x.1,x.2,lookup_complete l (color_distinct l inside) x present,
      (bit_literal _ _).mpr one⟩

def extend (φ : Formula) (b : Occurrence φ → Bool) (_ : Channel) (s : Slot (side φ)) : Bit := by
  classical
  exact if h : ∃ x : Occurrence φ, slots φ x = s then boolBit (b h.choose) else 0

theorem restrict_extend (φ : Formula) (b : Occurrence φ → Bool) :
    assignment φ (extend φ b) = b := by
  classical
  funext p
  unfold assignment extend
  have found : ∃ x, slots φ x = slots φ p := ⟨p,rfl⟩
  rw [dif_pos found,Equiv.symm_apply_apply]
  rw [(slots φ).injective found.choose_spec]

theorem exact_reduction (φ : Formula) :
    (∃ w : Channel → Slot (side φ) → Bit, Satisfies (clauses φ) w) ↔ Satisfiable φ := by
  rw [← expanded_iff φ,← expanded_clauses φ]
  constructor
  · rintro ⟨w,sat⟩
    exact ⟨assignment φ w,(assignment_correct φ w).mp sat⟩
  · rintro ⟨b,sat⟩
    refine ⟨extend φ b,(assignment_correct φ (extend φ b)).mpr ?_⟩
    rw [restrict_extend]
    exact sat

end RSGPaper.QuarticSATEncoding

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticSATGraph

open RSGRecognition
open QuarticSATWidth
open QuarticSATEncoding
open QuarticGraphReduction
open QuarticGraphSize

theorem bounded_order (φ : Formula) :
    Nat.cast (R := ℝ) ((2 : ℕ)^(17*coloredExponent (side φ)+1)) ≤
      (2 : ℝ)^(829601*((formulaSize φ : ℝ)+1)^(1/4:ℝ)) := by
  let root : ℝ := ((formulaSize φ : ℝ)+1)^(1/4:ℝ)
  have formula_ge : (1 : ℝ) ≤ (formulaSize φ : ℝ)+1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (formulaSize φ)]
  have root_ge : 1 ≤ root := Real.one_le_rpow formula_ge (by norm_num)
  have side_ge : (side φ : ℝ)+1 ≤ 4*root := by
    linarith [width_rpow φ]
  have exponent_le : (coloredExponent (side φ) : ℝ) ≤ 12200*((side φ : ℝ)+1) := by
    exact_mod_cast colored_exponent_bound (side φ)
  have bound : ((17*coloredExponent (side φ)+1 : ℕ) : ℝ) ≤ 829601*root := by
    push_cast
    linarith
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) bound

end RSGPaper.QuarticSATGraph

end

section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition
open QuarticEffectiveGraph
open QuarticGraphReduction
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout
open QuarticLabelAction
open ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}

theorem size (side : ℕ) : vertexCount side = 2^(17*QuarticGraphSize.coloredExponent side+1) := by
  have card := Fintype.card_congr (QuarticVertexNumbers.vertexIndex (chart side))
  rw [Fintype.card_fin,graph_order] at card
  exact card.symm

end RSGPaper.QuarticEffectiveExport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticPaddingMachine

open RSGRecognition
open Turing
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

noncomputable def machine : TM2ComputableAux Bool Bool :=
  ⟨(Loop.machine program.machine).tm,Equiv.refl Bool,Equiv.refl Bool⟩

private theorem fold_double (count original : Word) (size : ℕ) :
    count.foldl (fun x b => double (x,b)) (original,List.replicate size false) =
      (original,List.replicate (size*2^count.length) false) := by
  induction count generalizing size with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons,double,← List.replicate_add,ih,List.length_cons,pow_succ]
    congr 2
    ring

private theorem word_encoding_length (w : Word) : (encodeList encodeBool w).length = 3*w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    rw [EncodedList.cons_length,ih,List.length_cons]
    change 2*1+1+3*rest.length = 3*(rest.length+1)
    omega

private theorem state_encoding_length (count original padding : Word) :
    (enc (α := State) (count,original,padding)).length = 6*count.length+6*original.length+3*padding.length+2 := by
  change (encodePair (encodeList encodeBool) (encodePair (encodeList encodeBool) (encodeList encodeBool))
    (count,original,padding)).length = _
  simp only [encodePair_length,word_encoding_length]
  omega

theorem result_length (count original : Word) :
    (enc (α := Accumulator) (result count original)).length = 6*original.length+3*2^count.length+1 := by
  change (encodePair (encodeList encodeBool) (encodeList encodeBool)
    (original,List.replicate (2^count.length) false)).length = _
  simp only [encodePair_length,word_encoding_length,List.length_replicate]
  omega

theorem bounded (count original : Word) : BoundedRun (enc : State → Word)
    (ListFold.body false double) (storage count original) (count.length+1) (seed count original) (result count original) := by
  have out : ListFold.result double (seed count original) = result count original := by
    unfold ListFold.result seed result
    simpa only [List.replicate_one,one_mul] using fold_double count original 1
  rw [← out]
  apply ListFold.run encodeBool (enc : Accumulator → Word) false double count (original,[false])
  intro pre suf split
  rw [show ([false] : Word) = List.replicate 1 false from rfl,fold_double]
  change (enc (α := State) (suf,original,List.replicate (1*2^pre.length) false)).length ≤ _
  rw [one_mul,state_encoding_length,List.length_replicate]
  have available : pre.length ≤ count.length := by rw [split,List.length_append]; omega
  have pending : suf.length ≤ count.length := by rw [split,List.length_append]; omega
  have power := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) available
  unfold storage
  omega

theorem outputs (count original : Word) : Nonempty (TM2OutputsInTime machine.tm
    (enc (α := State) (seed count original)) (some (enc (α := Accumulator) (result count original))) (time count original)) := by
  obtain ⟨t,within,trace⟩ := program.run_loop (bounded count original)
  exact ⟨⟨⟨t,trace.iterate_eq⟩,within⟩⟩

end RSGPaper.QuarticPaddingMachine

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

namespace RSGPaper.TimedMachine

open RSGRecognition
open OAI.MetricKMedian.Binary
open Turing

structure Program {A B : Type} (ea : A → Word) (eb : B → Word) (f : A → B) (time : A → ℕ) where
  machine : Machine
  outputs : ∀ a, TM2OutputsInTime machine.tm (ea a) (some (eb (f a))) (time a)

variable {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
  {f : A → B} {g : B → C} {T : A → ℕ} {U : B → ℕ}

def ofPoly (p : PolyProgram ea eb f) : Program ea eb f (fun a => p.time.eval (ea a).length) :=
  ⟨p.machine, p.outputs⟩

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

def compose (p : Program ea eb f T) (q : Program eb ec g U) :
    Program ea ec (g ∘ f) (fun a => T a + (2 * (eb (f a)).length + 2) + U (f a)) where
  machine := Compose.machine p.machine q.machine
  outputs a := by
    let hp := p.outputs a
    let hq := q.outputs (f a)
    have tp : Trace p.machine.step hp.steps (p.machine.initialCfg (ea a)) (p.machine.finalCfg (eb (f a))) :=
      Trace.of_iterate hp.evals_in_steps
    have tq : Trace q.machine.step hq.steps (q.machine.initialCfg (eb (f a))) (q.machine.finalCfg (ec (g (f a)))) :=
      Trace.of_iterate hq.evals_in_steps
    have h := Compose.run p.machine q.machine tp tq
    refine ⟨⟨_, h.iterate_eq⟩, ?_⟩
    have bp := hp.steps_le_m
    have bq := hq.steps_le_m
    change hp.steps + 2 * (eb (f a)).length + 2 + hq.steps ≤ _
    omega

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

private theorem multiply_constant (rate : 0 ≤ e) (k : ℕ) {a : Word → ℝ}
    (nonneg : ∀ w, 0 ≤ a w) (bounded : Bounded e a) : Bounded e (fun w => (k : ℝ)*a w) :=
  TimeEnvelope.mul rate nonneg (TimeEnvelope.const rate k) bounded

theorem output_bounded (rate : 0 ≤ e) (count : Word → Word)
    (big : Bounded e (fun w => (((2 : ℕ)^(count w).length : ℕ) : ℝ))) :
    Bounded e (fun w => (((enc (α := Accumulator) (result (count w) w)).length : ℕ) : ℝ)) := by
  have original := multiply_constant rate 6 (by intro w; positivity) (TimeEnvelope.length rate)
  have padded := multiply_constant rate 3 (by intro w; positivity) big
  have bound := TimeEnvelope.add rate (TimeEnvelope.add rate original padded) (TimeEnvelope.const rate 1)
  simpa [result_length,Nat.cast_add,Nat.cast_mul] using bound

end RSGPaper.QuarticPaddingBounds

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

noncomputable def expansion : TimedMachine.Program inputEncoder (enc : Accumulator → Word)
    padded (fun w => time (count w) w) :=
  ⟨Loop.machine program.machine,fun w => Classical.choice (outputs (count w) w)⟩

noncomputable def construction := TimedMachine.compose preparation expansion

end RSGPaper.QuarticPaddingPipeline

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticJointCompiler

open RSGRecognition
open QuarticPaddingPipeline
open QuarticPaddingMachine
open QuarticEffectiveExport
open QuarticSATWidth
open QuarticSATGraph
open QuarticSATEncoding
open QuarticGraphReduction
open SubexpTransfer
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

noncomputable def emitProgram {build : Accumulator → Word} (poly : Poly build) :
    PolyProgram (enc : Accumulator → Word) id build :=
  poly.program.comp BooleanLists.unpackProgram

private theorem quarter : (0 : ℝ) ≤ 1/4 := by norm_num

attribute [local irreducible] formulaSize

theorem joint_of_padded_with_generator_cap {build : Accumulator → Word} (poly : Poly build) (correct : CorrectWithCap build) :
    JointFourthRootReductionWithGeneratorCap := by
  let emit := emitProgram poly
  let full := TimedMachine.compose construction (TimedMachine.ofPoly emit)
  let padTime (w : Word) := prepCode.time.eval w.length+ (2*(inputEncoder w).length+2)+ time (count w) w
  let bytes (w : Word) := (enc (α := Accumulator) (padded w)).length
  let total (w : Word) := padTime w+(2*bytes w+2)+emit.time.eval (bytes w)
  have padBound : TimeEnvelope.Bounded (1/4:ℝ) (fun w => (padTime w : ℝ)) := construction_bound
  have bytesBound : TimeEnvelope.Bounded (1/4:ℝ) (fun w => (bytes w : ℝ)) :=
    QuarticPaddingBounds.output_bounded quarter count padding_bound
  have copyBound := TimeEnvelope.add quarter
    (TimeEnvelope.mul quarter (by intro; positivity) (TimeEnvelope.const quarter 2) bytesBound)
    (TimeEnvelope.const quarter 2)
  have emitBound := TimeEnvelope.polynomial quarter emit.time bytesBound
  have bound : TimeEnvelope.Bounded (1/4:ℝ) (fun w => (total w : ℝ)) := by
    have b := TimeEnvelope.add quarter (TimeEnvelope.add quarter padBound copyBound) emitBound
    simpa only [total,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using b
  obtain ⟨K,bound⟩ := bound
  let C := K+829601
  refine ⟨C,TimedMachine.aux full,build ∘ padded,?_⟩
  intro φ
  constructor
  · have executed : RunsWithin id (TimedMachine.aux full) (build ∘ padded) (formulaWord φ)
        (total (formulaWord φ)) := TimedMachine.runsWithin full _
    refine ChartTime.monotone executed ?_
    have tight := bound (formulaWord φ)
    have more : TimeEnvelope.base (1/4:ℝ) (formulaWord φ)^K ≤
        TimeEnvelope.base (1/4:ℝ) (formulaWord φ)^C := by
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (TimeEnvelope.two_le_base quarter _))
        (Nat.le_add_right _ _)
    have exactTotal := tight.trans more
    rwa [TimeEnvelope.pow_eq,satTimeBound,SATNormalize.size_of_formula] at exactTotal
  · obtain ⟨labels,table,width,labelWidth,produced⟩ := correct φ
    have positive : 0 < side φ := (show 0 < (3 : ℕ) by decide).trans_le (enough φ).1
    obtain ⟨connected,trans,bip,prime,two,nil,vertex,edge,charted,gens,rs,cap⟩ :=
      verified_with_generator_cap (clauses φ) labels table labelWidth width positive (nonempty_clauses φ)
    refine ⟨vertexCount (side φ),numbered (clauses φ) labels,decAdj (clauses φ) labels,numberedChart (side φ),
      numberedGeneratorsWithCap (clauses φ) table width,produced,?_,cap,?_,
      connected,trans,bip,prime,two,nil,vertex,edge,
      charted,gens,rs.trans (exact_reduction φ)⟩
    · rw [size]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ 17*QuarticGraphSize.coloredExponent (side φ)+1)
    · rw [size]
      refine (bounded_order φ).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have larger : (829601 : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.le_add_left 829601 K
      have base : 0 ≤ (formulaSize φ : ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
      exact mul_le_mul_of_nonneg_right larger (Real.rpow_nonneg base (1/4:ℝ))

end RSGPaper.QuarticJointCompiler

end


theorem solution :
∀ {build : RSGPaper.QuarticPaddingMachine.Accumulator → RSGRecognition.Word},
  OAI.MetricKMedian.Binary.Automatic.Poly build →
    RSGPaper.QuarticJointCompiler.CorrectWithCap build → RSGPaper.SubexpTransfer.JointFourthRootReductionWithGeneratorCap := by
  exact RSGPaper.QuarticJointCompiler.joint_of_padded_with_generator_cap
