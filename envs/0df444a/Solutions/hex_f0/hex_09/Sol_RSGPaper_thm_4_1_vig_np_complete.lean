-- Prove2me | solution 1 for RSGPaper.thm_4_1_vig_np_complete
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T22:46:46.434637+00:00
-- url     : https://prove2.me/submissions/9acb65c2-3533-402c-b730-cf31eaebbbbf

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Theorems.hex_cb.hex_3b.Thm_RSGPaper_VIGStrip_stripGraph_isVIG_iff
import Theorems.hex_eb.hex_ab.Thm_RSGPaper_prop_3_3_recognition_in_np
import Theorems.hex_fa.hex_00.Thm_RSGRecognition_three_sat_hard
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

/- From Work_RSGFormulaEncoding.lean. -/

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

theorem singleton_not_threeSAT : ¬ threeSAT [false] := by
  rintro ⟨formula, hword, _⟩
  cases formula with
  | nil => simp [formulaWord] at hword
  | cons clause rest =>
      rw [formulaWord_cons] at hword
      have hlength := congrArg List.length hword
      simp [literalWord, frame] at hlength

end RSGRecognition.FormulaEncoding

/- From Work_VIGGraphWord.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGGraphWord

open RSGRecognition

private theorem vig_is_iso_invariant_aux {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (vig : IsVIG G) : IsVIG H := by
  intro x
  obtain ⟨f, square, nontrivial, fixes, moves⟩ := vig (e.symm x)
  let action : W → W := fun y => e (f.val (e.symm y))
  have twiceF : Function.Involutive f.val := fun y => congrArg (fun g : GraphAut G => g.val y) square
  have twice : Function.Involutive action := by
    intro y
    change e (f.val (e.symm (e (f.val (e.symm y))))) = y
    rw [RelIso.symm_apply_apply, twiceF, RelIso.apply_symm_apply]
  have preserves (y z : W) : H.Adj (action y) (action z) ↔ H.Adj y z := by
    change H.Adj (e (f.val (e.symm y))) (e (f.val (e.symm z))) ↔ H.Adj y z
    exact e.map_rel_iff.trans ((f.property _ _).trans e.symm.map_rel_iff)
  let g : GraphAut H := ⟨⟨action, action, twice, twice⟩, preserves⟩
  refine ⟨g, Subtype.ext (Equiv.ext twice), ?_, ?_, ?_⟩
  · intro same
    apply nontrivial
    apply Subtype.ext
    apply Equiv.ext
    intro y
    have equality := congrArg (fun g : GraphAut H => g.val (e y)) same
    change e (f.val (e.symm (e y))) = e y at equality
    rw [RelIso.symm_apply_apply] at equality
    exact e.injective equality
  · change e (f.val (e.symm x)) = x
    rw [fixes, RelIso.apply_symm_apply]
  · intro y edge same
    have mapped : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr edge
    apply moves (e.symm y) mapped
    change e (f.val (e.symm y)) = y at same
    exact e.injective (same.trans (e.apply_symm_apply y).symm)

theorem vig_iff_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsVIG G ↔ IsVIG H :=
  ⟨vig_is_iso_invariant_aux e, vig_is_iso_invariant_aux e.symm⟩

private theorem prefix_length (n : ℕ) (tail : Word) :
    (List.replicate n true ++ false :: tail).findIdx (!·) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.findIdx_cons, ih]

private theorem flatten_eq_rows {A : Type} (width : ℕ) {xs ys : List (List A)}
    (lengths : xs.length = ys.length)
    (xWidth : ∀ row ∈ xs, row.length = width)
    (yWidth : ∀ row ∈ ys, row.length = width)
    (equal : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp lengths.symm).symm
  | cons x xt ih =>
    cases ys with
    | nil => simp at lengths
    | cons y yt =>
      have xLength := xWidth x (by simp)
      have yLength := yWidth y (by simp)
      change x ++ xt.flatten = y ++ yt.flatten at equal
      have first := congrArg (List.take width) equal
      rw [← xLength, List.take_left, xLength, ← yLength, List.take_left] at first
      have rest := congrArg (List.drop width) equal
      rw [← xLength, List.drop_left, xLength, ← yLength, List.drop_left] at rest
      have tails := ih (by simpa using lengths)
        (fun row mem => xWidth row (List.mem_cons_of_mem _ mem))
        (fun row mem => yWidth row (List.mem_cons_of_mem _ mem)) rest
      rw [first, tails]

theorem vigLanguage_graphWord {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) :
    vigLanguage (graphWord G adj) ↔ IsVIG G := by
  constructor
  · rintro ⟨m, H, decH, same, vig⟩
    have size := congrArg (fun w => w.findIdx (!·)) same
    simp only [graphWord, List.append_assoc, List.singleton_append, prefix_length] at size
    subst m
    have equal : G = H := by
      let rowsG := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => @decide (G.Adj i j) (adj i j)
      let rowsH := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => @decide (H.Adj i j) (decH i j)
      have identicalMatrices : rowsG.flatten = rowsH.flatten := by
        change (List.replicate n true ++ [false]) ++ rowsG.flatten =
          (List.replicate n true ++ [false]) ++ rowsH.flatten at same
        exact List.append_cancel_left same
      have identicalRows : rowsG = rowsH := by
        refine flatten_eq_rows n (by simp [rowsG, rowsH]) ?_ ?_ identicalMatrices
        · simp [rowsG]
        · simp [rowsH]
      ext i j
      have bit := congrArg (fun w : List (List Bool) =>
        ((w[i.val]?).getD [])[j.val]?.getD false) identicalRows
      simpa [rowsG, rowsH, i.isLt, j.isLt] using bit
    rwa [equal]
  · intro vig
    exact ⟨n, G, adj, rfl, vig⟩

/-- Serialize a graph by the order of its supplied vertex enumeration. -/
def encode {A : Type} (vertices : List A) (adjacent : A → A → Bool) : Word :=
  vertices.map (fun _ => true) ++ [false] ++ vertices.flatMap (fun u => vertices.map (adjacent u))

private def label {A V : Type} (vertices : List A) (code : V → A)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) (x : V) : {a // a ∈ vertices} :=
  ⟨code x, (membership _).mpr ⟨x, rfl⟩⟩

private theorem label_bijective {A V : Type} (vertices : List A)
    (code : V → A) (injective : Function.Injective code)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) :
    Function.Bijective (label vertices code membership) := by
  refine ⟨fun x y e => injective (congrArg Subtype.val e), ?_⟩
  intro a
  obtain ⟨x, hx⟩ := (membership a.val).mp a.property
  exact ⟨x, Subtype.ext hx⟩

/-- Reconcile a duplicate-free enumeration of numeric labels with the underlying vertices. -/
noncomputable def enumerationOfCodes {A V : Type} [DecidableEq A] (vertices : List A)
    (nodup : vertices.Nodup) (code : V → A) (injective : Function.Injective code)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) : Fin vertices.length ≃ V :=
  (List.Nodup.getEquiv vertices nodup).trans
    (Equiv.ofBijective _ (label_bijective vertices code injective membership)).symm

theorem enumerationOfCodes_get {A V : Type} [DecidableEq A] (vertices : List A)
    (nodup : vertices.Nodup) (code : V → A) (injective : Function.Injective code)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) (i : Fin vertices.length) :
    code (enumerationOfCodes vertices nodup code injective membership i) = vertices.get i := by
  let e := Equiv.ofBijective _ (label_bijective vertices code injective membership)
  change (e (e.symm (List.Nodup.getEquiv vertices nodup i))).val = vertices.get i
  rw [Equiv.apply_symm_apply]
  rfl

abbrev Promise (d : ℕ) (w : Word) :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
    w = graphWord G adj ∧ G.Connected ∧ G.IsBipartite ∧ ∀ x, (G.neighborSet x).ncard ≤ d

/-- The matrix serializer preserves the graph and all the properties used in the hardness promise. -/
theorem encode_spec {A V : Type} (vertices : List A) (adjacent : A → A → Bool)
    (enumeration : Fin vertices.length ≃ V) (G : SimpleGraph V)
    (correct : ∀ i j, adjacent (vertices.get i) (vertices.get j) = true ↔ G.Adj (enumeration i) (enumeration j))
    (d : ℕ) (connected : G.Connected) (bipartite : G.IsBipartite)
    (bounded : ∀ x, (G.neighborSet x).ncard ≤ d) :
    Promise d (encode vertices adjacent) ∧ (vigLanguage (encode vertices adjacent) ↔ IsVIG G) := by
  let H := G.comap enumeration
  let e : H ≃g G := SimpleGraph.Iso.comap enumeration G
  let adjH : DecidableRel H.Adj := fun i j =>
    decidable_of_iff (adjacent (vertices.get i) (vertices.get j) = true) (correct i j)
  have matrix (i j : Fin vertices.length) :
      adjacent (vertices.get i) (vertices.get j) = @decide (H.Adj i j) (adjH i j) := by
    have membership := correct i j
    cases h : adjacent (vertices.get i) (vertices.get j)
    · have absent : ¬ H.Adj i j := fun edge => Bool.false_ne_true (h ▸ membership.mpr edge)
      exact (@decide_eq_false _ (adjH i j) absent).symm
    · exact (@decide_eq_true _ (adjH i j) (membership.mp h)).symm
  have encoding : encode vertices adjacent = graphWord H adjH := by
    simp only [encode, graphWord, List.flatMap_def, ← List.ofFn_getElem_eq_map, List.ofFn_const]
    congr 2
    exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => matrix i j))
  have degrees (x : Fin vertices.length) : (H.neighborSet x).ncard ≤ d := by
    have equal := Nat.card_congr (e.mapNeighborSet x)
    simp only [Nat.card_coe_set_eq] at equal
    exact equal.le.trans (bounded (e x))
  exact ⟨⟨_, H, adjH, encoding, e.connected_iff.mpr connected,
    bipartite.of_hom e.toHom, degrees⟩, by
    rw [encoding, vigLanguage_graphWord, vig_iff_of_iso e]⟩

end RSGPaper.VIGGraphWord

/- From Work_VIGClauseConstraints.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGClauseConstraints

open RSGRecognition

abbrev Bit := ZMod 2

/-- The sign determines whether the homogenizing bit is added to the variable. -/
def literalValue (valueOf : ℕ → Bit) (marker : Bit) (l : Literal) : Bit :=
  valueOf l.1 + if l.2 then 0 else marker

/-- Two homogeneous quadratic equations encode a clause with one auxiliary bit. -/
def clauseEquations (valueOf : ℕ → Bit) (marker auxiliary : Bit) (clause : Clause) : Prop :=
  auxiliary * marker + (marker + literalValue valueOf marker (clause 0)) *
      (marker + literalValue valueOf marker (clause 1)) = 0 ∧
  auxiliary * (marker + literalValue valueOf marker (clause 2)) = 0

private theorem raw_clause_iff (a b c : Bit) :
    (∃ y : Bit, y + (1 + a) * (1 + b) = 0 ∧ y * (1 + c) = 0) ↔
      a = 1 ∨ b = 1 ∨ c = 1 := by
  revert a b c
  decide

private theorem exists_fin_three {P : Fin 3 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem clauseEquations_iff (valueOf : ℕ → Bit) (clause : Clause) :
    (∃ auxiliary, clauseEquations valueOf 1 auxiliary clause) ↔
      ∃ i : Fin 3, literalValue valueOf 1 (clause i) = 1 := by
  rw [exists_fin_three]
  simpa only [clauseEquations, mul_one] using raw_clause_iff
    (literalValue valueOf 1 (clause 0)) (literalValue valueOf 1 (clause 1))
    (literalValue valueOf 1 (clause 2))

private def boolBit (b : Bool) : Bit := if b then 1 else 0

private theorem bool_literal (assignment : ℕ → Bool) (l : Literal) :
    literalValue (fun n => boolBit (assignment n)) 1 l = 1 ↔ assignment l.1 = l.2 := by
  have check : ∀ value sign : Bool, (boolBit value + if sign then 0 else 1) = 1 ↔ value = sign := by
    decide
  exact check (assignment l.1) l.2

private theorem decode_literal (valueOf : ℕ → Bit) (l : Literal) :
    literalValue valueOf 1 l = 1 ↔ decide (valueOf l.1 = 1) = l.2 := by
  have check : ∀ (value : Bit) (sign : Bool),
      (value + if sign then 0 else 1) = 1 ↔ decide (value = 1) = sign := by
    decide
  exact check (valueOf l.1) l.2

theorem satisfiable_iff_equations (formula : Formula) :
    Satisfiable formula ↔ ∃ (valueOf : ℕ → Bit) (aux : Fin formula.length → Bit),
      ∀ i : Fin formula.length, clauseEquations valueOf 1 (aux i) formula[i.val] := by
  classical
  constructor
  · rintro ⟨assignment, accepts⟩
    let valueOf := fun n => boolBit (assignment n)
    have choices (i : Fin formula.length) : ∃ auxiliary, clauseEquations valueOf 1 auxiliary formula[i.val] := by
      obtain ⟨j, satisfying⟩ := accepts formula[i.val] (List.getElem_mem i.isLt)
      exact (clauseEquations_iff valueOf _).mpr ⟨j, (bool_literal assignment _).mpr satisfying⟩
    exact ⟨valueOf, fun i => Classical.choose (choices i), fun i => Classical.choose_spec (choices i)⟩
  · rintro ⟨valueOf, aux, equations⟩
    refine ⟨fun n => decide (valueOf n = 1), ?_⟩
    intro clause member
    obtain ⟨i, h, equals⟩ := List.mem_iff_getElem.mp member
    subst clause
    let index : Fin formula.length := ⟨i, h⟩
    obtain ⟨j, satisfying⟩ := (clauseEquations_iff valueOf _).mp ⟨aux index, equations index⟩
    exact ⟨j, (decode_literal valueOf _).mp satisfying⟩

end RSGPaper.VIGClauseConstraints

/- From Work_VIGLocalGroups.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGClauseConstraints

open RSGRecognition

abbrev LocalBits := Fin 4 → Bit

structure LocalForm where
  value : LocalBits → LocalBits → Bit
  add_left : ∀ x y z, value (x + y) z = value x z + value y z
  add_right : ∀ x y z, value x (y + z) = value x y + value x z
  zero_left : ∀ x, value 0 x = 0
  zero_right : ∀ x, value x 0 = 0

@[ext] structure Label (form : LocalForm) where
  bits : LocalBits
  flag : Bit

private theorem bit_add_self (x : Bit) : x + x = 0 := by
  revert x
  decide

private theorem local_add_self (x : LocalBits) : x + x = 0 :=
  funext (fun i => bit_add_self (x i))

private def multiply {form : LocalForm} (x y : Label form) : Label form :=
  ⟨x.bits + y.bits, x.flag + y.flag + form.value x.bits y.bits⟩

private def unit {form : LocalForm} : Label form := ⟨0, 0⟩

private def inverse {form : LocalForm} (x : Label form) : Label form :=
  ⟨x.bits, x.flag + form.value x.bits x.bits⟩

instance (form : LocalForm) : Group (Label form) where
  mul := multiply
  one := unit
  inv := inverse
  mul_assoc x y z := by
    apply Label.ext
    · exact add_assoc x.bits y.bits z.bits
    · change (x.flag + y.flag + form.value x.bits y.bits) + z.flag + form.value (x.bits + y.bits) z.bits =
        x.flag + (y.flag + z.flag + form.value y.bits z.bits) + form.value x.bits (y.bits + z.bits)
      rw [form.add_left, form.add_right]
      abel
  one_mul x := by
    apply Label.ext
    · exact zero_add x.bits
    · change 0 + x.flag + form.value 0 x.bits = x.flag
      simp only [form.zero_left, zero_add, add_zero]
  mul_one x := by
    apply Label.ext
    · exact add_zero x.bits
    · change x.flag + 0 + form.value x.bits 0 = x.flag
      simp only [form.zero_right, add_zero]
  inv_mul_cancel x := by
    apply Label.ext
    · exact local_add_self x.bits
    · change (x.flag + form.value x.bits x.bits) + x.flag + form.value x.bits x.bits = 0
      calc
        _ = (x.flag + x.flag) + (form.value x.bits x.bits + form.value x.bits x.bits) := by abel
        _ = 0 := by simp only [bit_add_self, zero_add]

def labelCoordinates (form : LocalForm) : Label form ≃ LocalBits × Bit where
  toFun x := (x.bits, x.flag)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (form : LocalForm) : Fintype (Label form) :=
  Fintype.ofEquiv _ (labelCoordinates form).symm

theorem label_card (form : LocalForm) : Fintype.card (Label form) = 32 := by
  rw [Fintype.card_congr (labelCoordinates form), Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]
  decide

/-- The square has a zero bit vector and its flag is the value of the quadratic form. -/
theorem square_eq {form : LocalForm} (x : Label form) :
    x * x = ⟨0, form.value x.bits x.bits⟩ := by
  apply Label.ext
  · exact local_add_self x.bits
  · change x.flag + x.flag + form.value x.bits x.bits = form.value x.bits x.bits
    rw [bit_add_self, zero_add]

theorem square_iff {form : LocalForm} (x : Label form) :
    x * x = 1 ↔ form.value x.bits x.bits = 0 := by
  rw [square_eq]
  constructor
  · exact congrArg Label.flag
  · intro h
    rw [h]
    rfl

private def normalizedLiteral (sign : Bool) (marker value : Bit) : Bit :=
  marker + (value + if sign then 0 else marker)

private def firstBilinear (sign₁ sign₂ : Bool) (x y : LocalBits) : Bit :=
  x 1 * y 0 + normalizedLiteral sign₁ (x 0) (x 2) * normalizedLiteral sign₂ (y 0) (y 3)

private def secondBilinear (sign : Bool) (x y : LocalBits) : Bit :=
  x 1 * normalizedLiteral sign (y 0) (y 2)

def firstForm (sign₁ sign₂ : Bool) : LocalForm where
  value := firstBilinear sign₁ sign₂
  add_left := by
    intro x y z
    cases sign₁ <;> cases sign₂ <;> simp [firstBilinear, normalizedLiteral, Pi.add_apply] <;> ring
  add_right := by
    intro x y z
    cases sign₁ <;> cases sign₂ <;> simp [firstBilinear, normalizedLiteral, Pi.add_apply] <;> ring
  zero_left := by intro _; cases sign₁ <;> simp [firstBilinear, normalizedLiteral]
  zero_right := by intro _; cases sign₂ <;> simp [firstBilinear, normalizedLiteral]

def secondForm (sign : Bool) : LocalForm where
  value := secondBilinear sign
  add_left := by
    intro x y z
    simp only [secondBilinear, Pi.add_apply, add_mul]
  add_right := by
    intro x y z
    cases sign <;> simp [secondBilinear, normalizedLiteral, Pi.add_apply] <;> ring
  zero_left := by intro _; simp [secondBilinear]
  zero_right := by intro _; cases sign <;> simp [secondBilinear, normalizedLiteral]

def firstBits (valueOf : ℕ → Bit) (marker auxiliary : Bit) (clause : Clause) : LocalBits :=
  ![marker, auxiliary, valueOf (clause 0).1, valueOf (clause 1).1]

def secondBits (valueOf : ℕ → Bit) (marker auxiliary : Bit) (clause : Clause) : LocalBits :=
  ![marker, auxiliary, valueOf (clause 2).1, marker]

theorem squares_iff_clause (valueOf : ℕ → Bit) (marker auxiliary : Bit) (clause : Clause)
    (z₁ z₂ : Bit) :
    let x : Label (firstForm (clause 0).2 (clause 1).2) := ⟨firstBits valueOf marker auxiliary clause, z₁⟩
    let y : Label (secondForm (clause 2).2) := ⟨secondBits valueOf marker auxiliary clause, z₂⟩
    (x * x = 1 ∧ y * y = 1) ↔ clauseEquations valueOf marker auxiliary clause := by
  dsimp only
  rw [square_iff, square_iff]
  rfl

end RSGPaper.VIGClauseConstraints

/- From Work_VIGColoredGadget.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGColoredGadget

open RSGRecognition RSGPaper.VIGClauseConstraints

abbrev RawLabel := LocalBits × Bit
abbrev Occurrence (J : Type) := J × Fin 4

inductive Point (J : Type) where
  | element (block : J) (a : RawLabel)
  | arcStart (block : J) (a h : RawLabel)
  | arcEnd (block : J) (a h : RawLabel)
  | port (block : J) (slot : Fin 4) (value : Bit)

inductive Color (J : Type) where
  | element (block : J)
  | arcStart (block : J) (h : RawLabel)
  | arcEnd (block : J) (h : RawLabel)
  | port (block : J) (slot : Fin 4)

def color {J : Type} : Point J → Color J
  | .element j _ => .element j
  | .arcStart j _ h => .arcStart j h
  | .arcEnd j _ h => .arcEnd j h
  | .port j i _ => .port j i

def rawMul (form : LocalForm) (a b : RawLabel) : RawLabel :=
  labelCoordinates form ((labelCoordinates form).symm a * (labelCoordinates form).symm b)

def rawOne : RawLabel := (0, 0)

def rawInv (form : LocalForm) (a : RawLabel) : RawLabel :=
  labelCoordinates form ((labelCoordinates form).symm a)⁻¹

theorem rawMul_one (form : LocalForm) (a : RawLabel) : rawMul form a rawOne = a := by
  change labelCoordinates form ((labelCoordinates form).symm a * 1) = a
  rw [mul_one, Equiv.apply_symm_apply]

theorem rawOne_mul (form : LocalForm) (a : RawLabel) : rawMul form rawOne a = a := by
  change labelCoordinates form (1 * (labelCoordinates form).symm a) = a
  rw [one_mul, Equiv.apply_symm_apply]

theorem rawMul_assoc (form : LocalForm) (a b c : RawLabel) :
    rawMul form (rawMul form a b) c = rawMul form a (rawMul form b c) := by
  simp only [rawMul, Equiv.symm_apply_apply, mul_assoc]

theorem rawMul_mul_inv (form : LocalForm) (a b : RawLabel) :
    rawMul form (rawMul form a b) (rawInv form b) = a := by
  simp [rawMul, rawInv, mul_assoc]

theorem rawMul_left_injective (form : LocalForm) (a : RawLabel) : Function.Injective (rawMul form a) := by
  intro b c same
  apply (labelCoordinates form).symm.injective
  exact mul_left_cancel ((labelCoordinates form).injective same)

theorem rawMul_right_injective (form : LocalForm) (a : RawLabel) :
    Function.Injective (fun b => rawMul form b a) := by
  intro b c same
  apply (labelCoordinates form).symm.injective
  exact mul_right_cancel ((labelCoordinates form).injective same)

theorem raw_square_iff (form : LocalForm) (a : RawLabel) :
    rawMul form a a = rawOne ↔ form.value a.1 a.1 = 0 := by
  change labelCoordinates form ((labelCoordinates form).symm a * (labelCoordinates form).symm a) =
    labelCoordinates form (1 : Label form) ↔ _
  rw [(labelCoordinates form).injective.eq_iff, square_iff]
  rfl

@[simp] theorem rawMul_bits (form : LocalForm) (a b : RawLabel) (slot : Fin 4) :
    (rawMul form a b).1 slot = a.1 slot + b.1 slot := rfl

def SyncRelated {J : Type} (sync : Occurrence J → Occurrence J → Prop) (a b : Occurrence J) : Prop :=
  sync a b ∨ sync b a

def gadgetAdj {J : Type} (forms : J → LocalForm) (sync : Occurrence J → Occurrence J → Prop) :
    Point J → Point J → Prop
  | .element j a, .arcStart k b _ | .arcStart k b _, .element j a => j = k ∧ a = b
  | .arcStart j a h, .arcEnd k b h' | .arcEnd k b h', .arcStart j a h => j = k ∧ a = b ∧ h = h'
  | .arcEnd j a h, .element k b | .element k b, .arcEnd j a h => j = k ∧ rawMul (forms j) a h = b
  | .element j a, .port k i b | .port k i b, .element j a => j = k ∧ a.1 i = b
  | .port j i b, .port k ℓ c => SyncRelated sync (j, i) (k, ℓ) ∧ b = c
  | _, _ => False

/-- A colored regular-action gadget with bit ports and matching edges between occurrences. -/
def graph {J : Type} (forms : J → LocalForm) (sync : Occurrence J → Occurrence J → Prop)
    (irreflexive : ∀ p, ¬ sync p p) : SimpleGraph (Point J) where
  Adj := gadgetAdj forms sync
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> try exact h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro a h
    cases a <;> try exact h
    exact h.1.elim (irreflexive _) (irreflexive _)⟩

abbrev RespectsColor {J : Type} {G : SimpleGraph (Point J)} (f : GraphAut G) : Prop :=
  ∀ x, color (f.val x) = color x

private theorem element_shape {J : Type} {G : SimpleGraph (Point J)} (f : GraphAut G)
    (respect : RespectsColor f) (j : J) (a : RawLabel) :
    ∃ b, f.val (.element j a) = .element j b := by
  have equation := respect (.element j a)
  cases image : f.val (.element j a) with
  | element k b =>
    rw [image] at equation
    have same : k = j := Color.element.inj equation
    subst k
    exact ⟨b, rfl⟩
  | arcStart k b h => rw [image] at equation; simp [color] at equation
  | arcEnd k b h => rw [image] at equation; simp [color] at equation
  | port k i b => rw [image] at equation; simp [color] at equation

private theorem arcStart_shape {J : Type} {G : SimpleGraph (Point J)} (f : GraphAut G)
    (respect : RespectsColor f) (j : J) (a h : RawLabel) :
    ∃ b, f.val (.arcStart j a h) = .arcStart j b h := by
  have equation := respect (.arcStart j a h)
  cases image : f.val (.arcStart j a h) with
  | element k b => rw [image] at equation; simp [color] at equation
  | arcStart k b h' =>
    rw [image] at equation
    obtain ⟨rfl, rfl⟩ := Color.arcStart.inj equation
    exact ⟨b, rfl⟩
  | arcEnd k b h' => rw [image] at equation; simp [color] at equation
  | port k i b => rw [image] at equation; simp [color] at equation

private theorem arcEnd_shape {J : Type} {G : SimpleGraph (Point J)} (f : GraphAut G)
    (respect : RespectsColor f) (j : J) (a h : RawLabel) :
    ∃ b, f.val (.arcEnd j a h) = .arcEnd j b h := by
  have equation := respect (.arcEnd j a h)
  cases image : f.val (.arcEnd j a h) with
  | element k b => rw [image] at equation; simp [color] at equation
  | arcStart k b h' => rw [image] at equation; simp [color] at equation
  | arcEnd k b h' =>
    rw [image] at equation
    obtain ⟨rfl, rfl⟩ := Color.arcEnd.inj equation
    exact ⟨b, rfl⟩
  | port k i b => rw [image] at equation; simp [color] at equation

private theorem port_shape {J : Type} {G : SimpleGraph (Point J)} (f : GraphAut G)
    (respect : RespectsColor f) (j : J) (i : Fin 4) (b : Bit) :
    ∃ c, f.val (.port j i b) = .port j i c := by
  have equation := respect (.port j i b)
  cases image : f.val (.port j i b) with
  | element k a => rw [image] at equation; simp [color] at equation
  | arcStart k a h => rw [image] at equation; simp [color] at equation
  | arcEnd k a h => rw [image] at equation; simp [color] at equation
  | port k i' c =>
    rw [image] at equation
    obtain ⟨rfl, rfl⟩ := Color.port.inj equation
    exact ⟨c, rfl⟩

/-- The arc colors force an automorphism on a block to commute with every
right multiplication, so its action on element vertices is left translation. -/
theorem element_images_are_left_translations {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p}
    (f : GraphAut (graph forms sync irreflexive)) (respect : RespectsColor f) :
    ∃ translation : J → RawLabel, ∀ j a,
      f.val (.element j a) = .element j (rawMul (forms j) (translation j) a) := by
  classical
  let gadget := graph forms sync irreflexive
  let elements (j : J) (a : RawLabel) := Classical.choose (element_shape f respect j a)
  have element_spec (j : J) (a : RawLabel) : f.val (.element j a) = .element j (elements j a) :=
    Classical.choose_spec (element_shape f respect j a)
  have commutes (j : J) (a h : RawLabel) :
      elements j (rawMul (forms j) a h) = rawMul (forms j) (elements j a) h := by
    obtain ⟨b, startImage⟩ := arcStart_shape f respect j a h
    obtain ⟨c, endImage⟩ := arcEnd_shape f respect j a h
    have first : gadget.Adj (.element j a) (.arcStart j a h) := ⟨rfl, rfl⟩
    have middle : gadget.Adj (.arcStart j a h) (.arcEnd j a h) := ⟨rfl, rfl, rfl⟩
    have last : gadget.Adj (.arcEnd j a h) (.element j (rawMul (forms j) a h)) := ⟨rfl, rfl⟩
    have firstImage := (f.property _ _).mpr first
    have middleImage := (f.property _ _).mpr middle
    have lastImage := (f.property _ _).mpr last
    rw [element_spec, startImage] at firstImage
    rw [startImage, endImage] at middleImage
    rw [endImage, element_spec] at lastImage
    obtain ⟨_, first⟩ : j = j ∧ elements j a = b := firstImage
    obtain ⟨_, middle, _⟩ : j = j ∧ b = c ∧ h = h := middleImage
    obtain ⟨_, last⟩ : j = j ∧ rawMul (forms j) c h = elements j (rawMul (forms j) a h) := lastImage
    exact last.symm.trans (congrArg (fun x => rawMul (forms j) x h) (first.trans middle).symm)
  refine ⟨fun j => elements j rawOne, ?_⟩
  intro j a
  have h := commutes j rawOne a
  rw [rawOne_mul] at h
  exact (element_spec j a).trans (congrArg (Point.element j) h)

/-- Once the element action is known, incidence with the port determines its bit shift. -/
theorem port_image_of_elements {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p}
    (f : GraphAut (graph forms sync irreflexive)) (respect : RespectsColor f)
    (translation : J → RawLabel)
    (elements : ∀ j a, f.val (.element j a) = .element j (rawMul (forms j) (translation j) a))
    (j : J) (i : Fin 4) (b : Bit) :
    f.val (.port j i b) = .port j i ((translation j).1 i + b) := by
  obtain ⟨c, portImage⟩ := port_shape f respect j i b
  let a : RawLabel := (fun _ => b, 0)
  have incidence : (graph forms sync irreflexive).Adj (.element j a) (.port j i b) := ⟨rfl, rfl⟩
  have image := (f.property _ _).mpr incidence
  rw [elements, portImage] at image
  obtain ⟨_, bit⟩ : j = j ∧ (rawMul (forms j) (translation j) a).1 i = c := image
  rw [rawMul_bits] at bit
  exact portImage.trans (congrArg (Point.port j i) bit.symm)

theorem translation_squares {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p}
    (f : GraphAut (graph forms sync irreflexive)) (square : f * f = 1)
    (translation : J → RawLabel)
    (elements : ∀ j a, f.val (.element j a) = .element j (rawMul (forms j) (translation j) a)) :
    ∀ j, rawMul (forms j) (translation j) (translation j) = rawOne := by
  intro j
  have fixes : f.val (f.val (.element j rawOne)) = .element j rawOne :=
    congrArg (fun g : GraphAut (graph forms sync irreflexive) => g.val (.element j rawOne)) square
  rw [elements j rawOne, rawMul_one, elements j (translation j)] at fixes
  exact (Point.element.inj fixes).2

theorem translation_agrees_on_sync {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p}
    (f : GraphAut (graph forms sync irreflexive)) (respect : RespectsColor f)
    (translation : J → RawLabel)
    (elements : ∀ j a, f.val (.element j a) = .element j (rawMul (forms j) (translation j) a))
    {a b : Occurrence J} (related : SyncRelated sync a b) :
    (translation a.1).1 a.2 = (translation b.1).1 b.2 := by
  have edge : (graph forms sync irreflexive).Adj (.port a.1 a.2 0) (.port b.1 b.2 0) := ⟨related, rfl⟩
  have image := (f.property _ _).mpr edge
  simp only [port_image_of_elements f respect translation elements, add_zero] at image
  exact (show SyncRelated sync a b ∧ _ from image).2

private def translatePoint {J : Type} (forms : J → LocalForm) (left : J → RawLabel) : Point J → Point J
  | .element j a => .element j (rawMul (forms j) (left j) a)
  | .arcStart j a h => .arcStart j (rawMul (forms j) (left j) a) h
  | .arcEnd j a h => .arcEnd j (rawMul (forms j) (left j) a) h
  | .port j i b => .port j i ((left j).1 i + b)

private theorem translate_involutive {J : Type} (forms : J → LocalForm) (left : J → RawLabel)
    (square : ∀ j, rawMul (forms j) (left j) (left j) = rawOne) :
    Function.Involutive (translatePoint forms left) := by
  have twice (j : J) (a : RawLabel) :
      rawMul (forms j) (left j) (rawMul (forms j) (left j) a) = a := by
    rw [← rawMul_assoc, square, rawOne_mul]
  have twiceBit : ∀ t b : Bit, t + (t + b) = b := by decide
  intro x
  cases x <;> simp [translatePoint, twice, twiceBit]

private theorem translate_preserves {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p}
    (left : J → RawLabel)
    (agrees : ∀ a b, SyncRelated sync a b → (left a.1).1 a.2 = (left b.1).1 b.2) (x y : Point J) :
    (graph forms sync irreflexive).Adj (translatePoint forms left x) (translatePoint forms left y) ↔
      (graph forms sync irreflexive).Adj x y := by
  let action := fun j => rawMul (forms j) (left j)
  have elementStart (j k : J) (a b : RawLabel) :
      (j = k ∧ action j a = action k b) ↔ (j = k ∧ a = b) := by
    by_cases same : j = k
    · subst k
      simp [action, (rawMul_left_injective (forms j) (left j)).eq_iff]
    · simp [same]
  have startEnd (j k : J) (a b h h' : RawLabel) :
      (j = k ∧ action j a = action k b ∧ h = h') ↔ (j = k ∧ a = b ∧ h = h') := by
    by_cases same : j = k
    · subst k
      simp [action, (rawMul_left_injective (forms j) (left j)).eq_iff]
    · simp [same]
  have endElement (j k : J) (a h b : RawLabel) :
      (j = k ∧ rawMul (forms j) (action j a) h = action k b) ↔
        (j = k ∧ rawMul (forms j) a h = b) := by
    by_cases same : j = k
    · subst k
      simp [action, rawMul_assoc, (rawMul_left_injective (forms j) (left j)).eq_iff]
    · simp [same]
  have elementPort (j k : J) (a : RawLabel) (i : Fin 4) (b : Bit) :
      (j = k ∧ (action j a).1 i = (left k).1 i + b) ↔ (j = k ∧ a.1 i = b) := by
    by_cases same : j = k
    · subst k
      simp [action]
    · simp [same]
  have portPort (j k : J) (i ℓ : Fin 4) (b c : Bit) :
      (SyncRelated sync (j, i) (k, ℓ) ∧ (left j).1 i + b = (left k).1 ℓ + c) ↔
        (SyncRelated sync (j, i) (k, ℓ) ∧ b = c) := by
    by_cases related : SyncRelated sync (j, i) (k, ℓ)
    · simp [related, agrees (j, i) (k, ℓ) related]
    · simp [related]
  cases x <;> cases y
  all_goals first
    | rfl
    | exact elementStart _ _ _ _
    | exact startEnd _ _ _ _ _ _
    | exact endElement _ _ _ _ _
    | exact elementPort _ _ _ _ _
    | exact portPort _ _ _ _ _ _

theorem coloredPortExchange_iff {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p} (site : Occurrence J) :
    (∃ f : GraphAut (graph forms sync irreflexive), f * f = 1 ∧ RespectsColor f ∧
      f.val (.port site.1 site.2 0) = .port site.1 site.2 1) ↔
    ∃ left : J → RawLabel, (∀ j, rawMul (forms j) (left j) (left j) = rawOne) ∧
      (∀ a b, SyncRelated sync a b → (left a.1).1 a.2 = (left b.1).1 b.2) ∧ (left site.1).1 site.2 = 1 := by
  constructor
  · rintro ⟨f, square, respect, exchange⟩
    obtain ⟨left, elements⟩ := element_images_are_left_translations f respect
    refine ⟨left, translation_squares f square left elements, ?_, ?_⟩
    · intro a b h
      exact translation_agrees_on_sync f respect left elements h
    · have image := port_image_of_elements f respect left elements site.1 site.2 0
      rw [exchange, add_zero] at image
      exact (Point.port.inj image).2.2.symm
  · rintro ⟨left, square, agrees, marked⟩
    let map := translatePoint forms left
    have inv : Function.Involutive map := translate_involutive forms left square
    let f : GraphAut (graph forms sync irreflexive) := ⟨⟨map, map, inv, inv⟩, translate_preserves left agrees⟩
    refine ⟨f, Subtype.ext (Equiv.ext inv), ?_, ?_⟩
    · intro x
      cases x <;> rfl
    · change Point.port site.1 site.2 ((left site.1).1 site.2 + 0) = Point.port site.1 site.2 1
      rw [add_zero, marked]

end RSGPaper.VIGColoredGadget

/- From Work_VIGFormulaGadget.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGFormulaGadget

open RSGRecognition RSGPaper.VIGClauseConstraints RSGPaper.VIGColoredGadget

inductive SharedBit (C : Type) where
  | marker
  | inputBit (index : ℕ)
  | auxiliary (clause : C)
  deriving DecidableEq

abbrev ClauseIndex (F : Formula) := Fin F.length
abbrev Block (F : Formula) := ClauseIndex F × Bool

def forms (F : Formula) (block : Block F) : LocalForm :=
  let clause := F[block.1.val]
  if block.2 then secondForm (clause 2).2 else firstForm (clause 0).2 (clause 1).2

/-- Each clause has two blocks, with one port coordinate for each input to the
corresponding quadratic form. A repeated coordinate uses the same global bit. -/
def wire (F : Formula) (atPort : Occurrence (Block F)) : SharedBit (ClauseIndex F) :=
  let (block, slot) := atPort
  let clause := F[block.1.val]
  if block.2 then ![.marker, .auxiliary block.1, .inputBit (clause 2).1, .marker] slot
  else ![.marker, .auxiliary block.1, .inputBit (clause 0).1, .inputBit (clause 1).1] slot

structure SyncsWiring {J C : Type} (wire : Occurrence J → C) (sync : Occurrence J → Occurrence J → Prop) : Prop where
  respects : ∀ a b, SyncRelated sync a b → wire a = wire b
  connects : ∀ a b, wire a = wire b → Relation.ReflTransGen (SyncRelated sync) a b

private theorem valuation_of_sync {J C : Type} {wire : Occurrence J → C}
    {sync : Occurrence J → Occurrence J → Prop} (specified : SyncsWiring wire sync) (left : J → RawLabel)
    (agrees : ∀ a b, SyncRelated sync a b → (left a.1).1 a.2 = (left b.1).1 b.2) :
    ∃ valueOf : C → Bit, ∀ a, valueOf (wire a) = (left a.1).1 a.2 := by
  classical
  have agreesOnWire (a b : Occurrence J) (same : wire a = wire b) :
      (left a.1).1 a.2 = (left b.1).1 b.2 := by
    have path := specified.connects a b same
    clear same
    induction path with
    | refl => rfl
    | tail path edge ih => exact ih.trans (agrees _ _ edge)
  let valueOf (key : C) : Bit :=
    if has : ∃ a, wire a = key then
      (left (Classical.choose has).1).1 (Classical.choose has).2
    else 0
  refine ⟨valueOf, ?_⟩
  intro a
  have has : ∃ x, wire x = wire a := ⟨a, rfl⟩
  dsimp only [valueOf]
  rw [dif_pos has]
  exact agreesOnWire (Classical.choose has) a (Classical.choose_spec has)

private theorem first_bits (F : Formula) (index : ClauseIndex F) (valueOf : SharedBit (ClauseIndex F) → Bit) :
    (fun slot => valueOf (wire F ((index, false), slot))) =
      firstBits (fun n => valueOf (.inputBit n)) (valueOf .marker) (valueOf (.auxiliary index)) F[index.val] := by
  funext slot
  fin_cases slot <;> rfl

private theorem second_bits (F : Formula) (index : ClauseIndex F) (valueOf : SharedBit (ClauseIndex F) → Bit) :
    (fun slot => valueOf (wire F ((index, true), slot))) =
      secondBits (fun n => valueOf (.inputBit n)) (valueOf .marker) (valueOf (.auxiliary index)) F[index.val] := by
  funext slot
  fin_cases slot <;> rfl

private theorem equations_of_labels (F : Formula) (valueOf : SharedBit (ClauseIndex F) → Bit)
    (left : Block F → RawLabel) (correspondence : ∀ a, valueOf (wire F a) = (left a.1).1 a.2)
    (squares : ∀ j, rawMul (forms F j) (left j) (left j) = rawOne) (index : ClauseIndex F) :
    clauseEquations (fun n => valueOf (.inputBit n)) (valueOf .marker) (valueOf (.auxiliary index)) F[index.val] := by
  have first : (left (index, false)).1 =
      firstBits (fun n => valueOf (.inputBit n)) (valueOf .marker) (valueOf (.auxiliary index)) F[index.val] :=
    (funext fun slot => (correspondence ((index, false), slot)).symm).trans (first_bits F index valueOf)
  have second : (left (index, true)).1 =
      secondBits (fun n => valueOf (.inputBit n)) (valueOf .marker) (valueOf (.auxiliary index)) F[index.val] :=
    (funext fun slot => (correspondence ((index, true), slot)).symm).trans (second_bits F index valueOf)
  have firstZero := (raw_square_iff _ _).mp (squares (index, false))
  have secondZero := (raw_square_iff _ _).mp (squares (index, true))
  rw [first] at firstZero
  rw [second] at secondZero
  apply (squares_iff_clause _ _ _ _ (left (index, false)).2 (left (index, true)).2).mp
  rw [square_iff, square_iff]
  exact ⟨firstZero, secondZero⟩

/-- With the marker port pinned, a colored involution exists exactly when the
3-CNF formula is satisfiable. The wiring hypotheses are discharged by the
bounded-degree chains used in the source graph. -/
theorem formula_iff_coloredExchange (F : Formula) (chosen : ClauseIndex F)
    (sync : Occurrence (Block F) → Occurrence (Block F) → Prop) (irreflexive : ∀ a, ¬ sync a a)
    (specified : SyncsWiring (wire F) sync) :
    Satisfiable F ↔ ∃ f : GraphAut (graph (forms F) sync irreflexive),
      f * f = 1 ∧ RespectsColor f ∧
      f.val (.port (chosen, false) 0 0) = .port (chosen, false) 0 1 := by
  rw [coloredPortExchange_iff (site := ((chosen, false), 0)), satisfiable_iff_equations]
  constructor
  · rintro ⟨inputs, aux, equations⟩
    let valueOf : SharedBit (ClauseIndex F) → Bit
      | .marker => 1
      | .inputBit n => inputs n
      | .auxiliary i => aux i
    let left (j : Block F) : RawLabel := (fun i => valueOf (wire F (j, i)), 0)
    refine ⟨left, ?_, ?_, rfl⟩
    · rintro ⟨i, branch⟩
      apply (raw_square_iff _ _).mpr
      have zero := (squares_iff_clause inputs 1 (aux i) F[i.val] 0 0).mpr (equations i)
      rw [square_iff, square_iff] at zero
      cases branch
      · change (firstForm (F[i.val] 0).2 (F[i.val] 1).2).value
          (fun slot => valueOf (wire F ((i, false), slot)))
          (fun slot => valueOf (wire F ((i, false), slot))) = 0
        rw [first_bits]
        exact zero.1
      · change (secondForm (F[i.val] 2).2).value
          (fun slot => valueOf (wire F ((i, true), slot)))
          (fun slot => valueOf (wire F ((i, true), slot))) = 0
        rw [second_bits]
        exact zero.2
    · intro a b related
      exact congrArg valueOf (specified.respects a b related)
  · rintro ⟨left, squares, agreement, mark⟩
    obtain ⟨valueOf, correspondence⟩ := valuation_of_sync specified left agreement
    have marker : valueOf .marker = 1 := (correspondence ((chosen, false), 0)).trans mark
    refine ⟨fun n => valueOf (.inputBit n), fun i => valueOf (.auxiliary i), ?_⟩
    intro i
    have equation := equations_of_labels F valueOf left correspondence squares i
    rwa [marker] at equation

end RSGPaper.VIGFormulaGadget

/- From Work_VIGWiringChain.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGFormulaGadget

open RSGRecognition RSGPaper.VIGColoredGadget

/-- Within each wire, connect consecutive occurrences in rank order. -/
def follows {A C : Type} (wire : A → C) (rank : A → ℕ) (a b : A) : Prop :=
  wire a = wire b ∧ rank a < rank b ∧
    ¬ ∃ c, wire c = wire a ∧ rank a < rank c ∧ rank c < rank b

theorem follows_irrefl {A C : Type} (wire : A → C) (rank : A → ℕ) (a : A) :
    ¬ follows wire rank a a := fun h => (Nat.lt_irrefl _) h.2.1

private theorem follows_right_unique {A C : Type} {wire : A → C} {rank : A → ℕ}
    (rank_injective : Function.Injective rank) {a b c : A}
    (first : follows wire rank a b) (second : follows wire rank a c) : b = c := by
  rcases lt_trichotomy (rank b) (rank c) with order | equal | order
  · exact (second.2.2 ⟨b, first.1.symm, first.2.1, order⟩).elim
  · exact rank_injective equal
  · exact (first.2.2 ⟨c, second.1.symm, second.2.1, order⟩).elim

private theorem follows_left_unique {A C : Type} {wire : A → C} {rank : A → ℕ}
    (rank_injective : Function.Injective rank) {a b c : A}
    (first : follows wire rank b a) (second : follows wire rank c a) : b = c := by
  rcases lt_trichotomy (rank b) (rank c) with order | equal | order
  · exact (first.2.2 ⟨c, second.1.trans first.1.symm, order, second.2.1⟩).elim
  · exact rank_injective equal
  · exact (second.2.2 ⟨b, first.1.trans second.1.symm, order, first.2.1⟩).elim

private theorem reaches_forward {A C : Type} (wire : A → C) (rank : A → ℕ)
    (distance : ℕ) (a b : A) (measured : rank b - rank a = distance)
    (same : wire a = wire b) (order : rank a < rank b) :
    Relation.ReflTransGen (fun a b => follows wire rank a b ∨ follows wire rank b a) a b := by
  classical
  induction distance using Nat.strong_induction_on generalizing a b with
  | h distance ih =>
    by_cases between : ∃ c, wire c = wire a ∧ rank a < rank c ∧ rank c < rank b
    · obtain ⟨c, shares, after, before⟩ := between
      have first := ih (rank c - rank a) (by omega) a c rfl shares.symm after
      have second := ih (rank b - rank c) (by omega) c b rfl (shares.trans same) before
      exact first.trans second
    · exact Relation.ReflTransGen.single (Or.inl ⟨same, order, between⟩)

private theorem reverse_path {A : Type} {r : A → A → Prop}
    (symmetric : ∀ a b, r a b → r b a) {a b : A} (path : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail path edge ih => exact (Relation.ReflTransGen.single (symmetric _ _ edge)).trans ih

theorem follows_sync {J C : Type} (wire : Occurrence J → C) (rank : Occurrence J → ℕ)
    (rank_injective : Function.Injective rank) : SyncsWiring wire (follows wire rank) := by
  refine ⟨?_, ?_⟩
  · intro a b
    rintro (h | h)
    · exact h.1
    · exact h.1.symm
  · intro a b same
    rcases lt_trichotomy (rank a) (rank b) with order | equal | order
    · exact reaches_forward wire rank _ a b rfl same order
    · cases rank_injective equal
      exact Relation.ReflTransGen.refl
    · apply reverse_path (fun _ _ e => e.symm)
      exact reaches_forward wire rank _ b a rfl same.symm order

theorem follows_card_le_two {A C : Type} (wire : A → C) (rank : A → ℕ)
    (rank_injective : Function.Injective rank) (a : A) :
    Nat.card {b : A // follows wire rank a b ∨ follows wire rank b a} ≤ 2 := by
  let direction (b : {b : A // follows wire rank a b ∨ follows wire rank b a}) : Bool :=
    decide (rank a < rank b.val)
  have injective : Function.Injective direction := by
    intro b c same
    apply Subtype.ext
    rcases b.property with bAfter | bBefore <;> rcases c.property with cAfter | cBefore
    · exact follows_right_unique rank_injective bAfter cAfter
    · have impossible := same
      simp [direction, bAfter.2.1, not_lt_of_ge cBefore.2.1.le] at impossible
    · have impossible := same
      simp [direction, cAfter.2.1, not_lt_of_ge bBefore.2.1.le] at impossible
    · exact follows_left_unique rank_injective bBefore cBefore
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective direction injective

def occurrenceRank (F : Formula) (a : Occurrence (Block F)) : ℕ :=
  8 * a.1.1.val + 4 * a.1.2.toNat + a.2.val

theorem occurrenceRank_injective (F : Formula) : Function.Injective (occurrenceRank F) := by
  rintro ⟨⟨i, b⟩, s⟩ ⟨⟨j, c⟩, t⟩ equal
  change 8 * i.val + 4 * b.toNat + s.val = 8 * j.val + 4 * c.toNat + t.val at equal
  have sBound := s.isLt
  have tBound := t.isLt
  have bBound := b.toNat_lt
  have cBound := c.toNat_lt
  have sameIndex : i.val = j.val := by omega
  have sameBranch : b.toNat = c.toNat := by omega
  have sameSlot : s.val = t.val := by omega
  exact Prod.ext (Prod.ext (Fin.ext sameIndex) (by cases b <;> cases c <;> simp_all)) (Fin.ext sameSlot)

end RSGPaper.VIGFormulaGadget

/- From Work_VIGGadgetGraphProperties.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGColoredGadget

open RSGPaper.VIGClauseConstraints

private abbrev PointCoordinates (J : Type) :=
  (J × RawLabel) ⊕ ((J × RawLabel × RawLabel) ⊕ ((J × RawLabel × RawLabel) ⊕ (J × Fin 4 × Bit)))

private def pointCoordinates (J : Type) : Point J ≃ PointCoordinates J where
  toFun
    | .element j a => .inl (j, a)
    | .arcStart j a h => .inr (.inl (j, a, h))
    | .arcEnd j a h => .inr (.inr (.inl (j, a, h)))
    | .port j i b => .inr (.inr (.inr (j, i, b)))
  invFun
    | .inl (j, a) => .element j a
    | .inr (.inl (j, a, h)) => .arcStart j a h
    | .inr (.inr (.inl (j, a, h))) => .arcEnd j a h
    | .inr (.inr (.inr (j, i, b))) => .port j i b
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    intro x
    rcases x with ⟨j, a⟩ | (⟨j, a, h⟩ | (⟨j, a, h⟩ | ⟨j, i, b⟩)) <;> rfl

instance {J : Type} [Fintype J] : Fintype (Point J) :=
  Fintype.ofEquiv (PointCoordinates J) (pointCoordinates J).symm

private theorem rawLabel_card : Nat.card RawLabel = 32 := by
  rw [← Nat.card_congr (labelCoordinates (firstForm true true)), Nat.card_eq_fintype_card, label_card]

theorem point_card (J : Type) [Fintype J] : Fintype.card (Point J) = 2088 * Fintype.card J := by
  have rawCard : Fintype.card RawLabel = 32 := by simpa only [Nat.card_eq_fintype_card] using rawLabel_card
  rw [Fintype.card_congr (pointCoordinates J)]
  simp only [PointCoordinates, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, rawCard, ZMod.card]
  ring

private theorem reachable_ports {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ a, ¬ sync a a}
    {a b : Occurrence J} (path : Relation.ReflTransGen (SyncRelated sync) a b) (value : Bit) :
    (graph forms sync irreflexive).Reachable (.port a.1 a.2 value) (.port b.1 b.2 value) := by
  induction path with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail path edge ih =>
    exact ih.trans (SimpleGraph.Adj.reachable ⟨edge, rfl⟩)

/-- The regular action connects each block internally. The marker wire
connects the blocks through their zero-valued marker ports. -/
theorem gadget_connected {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ a, ¬ sync a a}
    (root : J) (markerPath : ∀ j, Relation.ReflTransGen (SyncRelated sync) (root, 0) (j, 0)) :
    (graph forms sync irreflexive).Connected := by
  let G := graph forms sync irreflexive
  have identity_reaches (j : J) (a : RawLabel) : G.Reachable (.element j rawOne) (.element j a) := by
    have first : G.Adj (.element j rawOne) (.arcStart j rawOne a) := ⟨rfl, rfl⟩
    have middle : G.Adj (.arcStart j rawOne a) (.arcEnd j rawOne a) := ⟨rfl, rfl, rfl⟩
    have last : G.Adj (.arcEnd j rawOne a) (.element j a) := ⟨rfl, rawOne_mul (forms j) a⟩
    exact first.reachable.trans (middle.reachable.trans last.reachable)
  have root_reaches (j : J) : G.Reachable (.port root 0 0) (.element j rawOne) := by
    have port := reachable_ports (forms := forms) (irreflexive := irreflexive) (markerPath j) 0
    have edge : G.Adj (.port j 0 0) (.element j rawOne) := ⟨rfl, rfl⟩
    exact port.trans edge.reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨.port root 0 0, ?_⟩
  intro x
  cases x with
  | element j a => exact (root_reaches j).trans (identity_reaches j a)
  | arcStart j a h =>
    have edge : G.Adj (.element j a) (.arcStart j a h) := ⟨rfl, rfl⟩
    exact (root_reaches j).trans ((identity_reaches j a).trans edge.reachable)
  | arcEnd j a h =>
    have edge : G.Adj (.element j (rawMul (forms j) a h)) (.arcEnd j a h) := ⟨rfl, rfl⟩
    exact (root_reaches j).trans ((identity_reaches j _).trans edge.reachable)
  | port j i b =>
    let a : RawLabel := (fun _ => b, 0)
    have edge : G.Adj (.element j a) (.port j i b) := ⟨rfl, rfl⟩
    exact (root_reaches j).trans ((identity_reaches j a).trans edge.reachable)

private theorem degree_le_pair {A : Type} {G : SimpleGraph A} {x a b : A}
    (inPair : ∀ y, G.Adj x y → y = a ∨ y = b) : (G.neighborSet x).ncard ≤ 2 := by
  have subset : G.neighborSet x ⊆ ({a, b} : Set A) := by
    intro y adjacent
    simpa using inPair y adjacent
  have pairBound : ({a, b} : Set A).ncard ≤ 2 := by
    simpa using Set.ncard_insert_le a ({b} : Set A)
  exact (Set.ncard_le_ncard subset).trans pairBound

private theorem element_degree_bound {J : Type} {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p} (j : J) (a : RawLabel) :
    ((graph forms sync irreflexive).neighborSet (.element j a)).ncard ≤ 68 := by
  let G := graph forms sync irreflexive
  let Keys := RawLabel ⊕ (RawLabel ⊕ Fin 4)
  let encode (neighbor : G.neighborSet (.element j a)) : Keys := by
    rcases neighbor with ⟨x, edge⟩
    cases x with
    | element _ _ => exact False.elim edge
    | arcStart _ _ h => exact .inl h
    | arcEnd _ _ h => exact .inr (.inl h)
    | port _ i _ => exact .inr (.inr i)
  let decode : Keys → Point J
    | .inl h => .arcStart j a h
    | .inr (.inl h) => .arcEnd j (rawMul (forms j) a (rawInv (forms j) h)) h
    | .inr (.inr i) => .port j i (a.1 i)
  have retraction (neighbor : G.neighborSet (.element j a)) : decode (encode neighbor) = neighbor.val := by
    rcases neighbor with ⟨x, edge⟩
    cases x with
    | element _ _ => exact False.elim edge
    | arcStart k b h =>
      obtain ⟨rfl, rfl⟩ : j = k ∧ a = b := edge
      rfl
    | arcEnd k b h =>
      obtain ⟨same, product⟩ : k = j ∧ rawMul (forms k) b h = a := edge
      subst k
      change Point.arcEnd j (rawMul (forms j) a (rawInv (forms j) h)) h = .arcEnd j b h
      rw [← product, rawMul_mul_inv]
    | port k i b =>
      obtain ⟨rfl, rfl⟩ : j = k ∧ a.1 i = b := edge
      rfl
  have injective : Function.Injective encode := by
    intro x y same
    apply Subtype.ext
    simpa only [retraction] using congrArg decode same
  have bound := Nat.card_le_card_of_injective encode injective
  simpa [G, Keys, Nat.card_sum, rawLabel_card, Nat.card_fin] using bound

private theorem port_degree_bound {J : Type} [Finite J] {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p}
    (syncBound : ∀ p, Nat.card {q : Occurrence J // SyncRelated sync p q} ≤ 2)
    (j : J) (i : Fin 4) (b : Bit) :
    ((graph forms sync irreflexive).neighborSet (.port j i b)).ncard ≤ 34 := by
  let G := graph forms sync irreflexive
  let Keys := RawLabel ⊕ {q : Occurrence J // SyncRelated sync (j, i) q}
  let encode (neighbor : G.neighborSet (.port j i b)) : Keys := by
    rcases neighbor with ⟨x, edge⟩
    cases x with
    | element k a => exact .inl a
    | arcStart _ _ _ => exact False.elim edge
    | arcEnd _ _ _ => exact False.elim edge
    | port k ℓ c =>
      have visible : SyncRelated sync (j, i) (k, ℓ) ∧ b = c := edge
      exact .inr ⟨(k, ℓ), visible.1⟩
  let decode : Keys → Point J
    | .inl a => .element j a
    | .inr k => .port k.val.1 k.val.2 b
  have retraction (neighbor : G.neighborSet (.port j i b)) : decode (encode neighbor) = neighbor.val := by
    rcases neighbor with ⟨x, edge⟩
    cases x with
    | element k a =>
      obtain ⟨rfl, _⟩ : k = j ∧ a.1 i = b := edge
      rfl
    | arcStart _ _ _ => exact False.elim edge
    | arcEnd _ _ _ => exact False.elim edge
    | port k ℓ c =>
      obtain ⟨_, rfl⟩ : SyncRelated sync (j, i) (k, ℓ) ∧ b = c := edge
      rfl
  have injective : Function.Injective encode := by
    intro x y same
    apply Subtype.ext
    simpa only [retraction] using congrArg decode same
  have bound := Nat.card_le_card_of_injective encode injective
  have ports := syncBound (j, i)
  simp only [G, Keys, Nat.card_sum, rawLabel_card, Nat.card_coe_set_eq] at bound
  omega

theorem gadget_degree_bound {J : Type} [Finite J] {forms : J → LocalForm}
    {sync : Occurrence J → Occurrence J → Prop} {irreflexive : ∀ p, ¬ sync p p}
    (syncBound : ∀ a, Nat.card {b : Occurrence J // SyncRelated sync a b} ≤ 2) (x : Point J) :
    ((graph forms sync irreflexive).neighborSet x).ncard ≤ 68 := by
  cases x with
  | element j a => exact element_degree_bound j a
  | port j i b => exact (port_degree_bound syncBound j i b).trans (by decide)
  | arcStart j a h =>
    apply le_trans
    · apply degree_le_pair (a := .element j a) (b := .arcEnd j a h)
      intro y adjacent
      cases y with
      | element k b =>
        obtain ⟨rfl, rfl⟩ : k = j ∧ b = a := adjacent
        exact Or.inl rfl
      | arcStart _ _ _ => exact False.elim adjacent
      | arcEnd k b h' =>
        obtain ⟨rfl, rfl, rfl⟩ : j = k ∧ a = b ∧ h = h' := adjacent
        exact Or.inr rfl
      | port _ _ _ => exact False.elim adjacent
    · decide
  | arcEnd j a h =>
    apply le_trans
    · apply degree_le_pair (a := .element j (rawMul (forms j) a h)) (b := .arcStart j a h)
      intro y adjacent
      cases y with
      | element k b =>
        obtain ⟨rfl, rfl⟩ : j = k ∧ rawMul (forms j) a h = b := adjacent
        exact Or.inl rfl
      | arcStart k b h' =>
        obtain ⟨rfl, rfl, rfl⟩ : k = j ∧ b = a ∧ h' = h := adjacent
        exact Or.inr rfl
      | arcEnd _ _ _ => exact False.elim adjacent
      | port _ _ _ => exact False.elim adjacent
    · decide

end RSGPaper.VIGColoredGadget

/- From Work_VIGColorRemoval.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGColorRemoval

open RSGRecognition

def armLength (c : ℕ) (arm : Fin 3) : ℕ := if arm = 0 then 1 else if arm = 1 then 2 else c + 3

private theorem armLength_positive (c : ℕ) (arm : Fin 3) : 0 < armLength c arm := by
  unfold armLength
  split_ifs <;> omega

private theorem armLength_le_long (c : ℕ) (arm : Fin 3) : armLength c arm ≤ c + 3 := by
  unfold armLength
  split_ifs <;> omega

abbrev Tail {V : Type} (color : V → ℕ) := Σ x : V, Σ arm : Fin 3, Fin (armLength (color x) arm)
abbrev Vertex {V : Type} (color : V → ℕ) := V ⊕ Tail color

private def tailBase {V : Type} {color : V → ℕ} (t : Tail color) : V × Fin 3 := (t.1, t.2.1)
private def offset {V : Type} {color : V → ℕ} (t : Tail color) : ℕ := t.2.2.val

private theorem tail_eq {V : Type} {color : V → ℕ} {a b : Tail color}
    (sameBase : tailBase a = tailBase b) (sameOffset : offset a = offset b) : a = b := by
  rcases a with ⟨x, i, p⟩
  rcases b with ⟨y, j, q⟩
  have bases : (x, i) = (y, j) := sameBase
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj bases
  obtain rfl : p = q := Fin.ext sameOffset
  rfl

private def tailAdj {V : Type} {color : V → ℕ} (a b : Tail color) : Prop :=
  tailBase a = tailBase b ∧ (offset a + 1 = offset b ∨ offset b + 1 = offset a)

private def adjacency {V : Type} (G : SimpleGraph V) {color : V → ℕ} : Vertex color → Vertex color → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr a | .inr a, .inl x => x = a.1 ∧ offset a = 0
  | .inr a, .inr b => tailAdj a b

/-- Encode each color by the lengths of three separate pendant paths. -/
def graph {V : Type} (G : SimpleGraph V) (color : V → ℕ) : SimpleGraph (Vertex color) where
  Adj := adjacency G
  symm := ⟨by
    intro a b h
    rcases a with x | a <;> rcases b with y | b
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | a) edge
    · exact G.irrefl edge
    · obtain ⟨_, step | step⟩ : tailAdj a a := edge
      · omega
      · omega⟩

private def first {V : Type} (color : V → ℕ) (x : V) (arm : Fin 3) : Tail color :=
  ⟨x, arm, ⟨0, armLength_positive (color x) arm⟩⟩

private theorem first_neighbor {V : Type} (G : SimpleGraph V) (color : V → ℕ) (x : V) (arm : Fin 3) :
    (graph G color).Adj (.inl x) (.inr (first color x arm)) := ⟨rfl, rfl⟩

private def predecessor {V : Type} {color : V → ℕ} (a : Tail color) : Vertex color :=
  if offset a = 0 then .inl a.1
  else .inr ⟨a.1, a.2.1, ⟨offset a - 1, lt_of_le_of_lt (Nat.sub_le _ _) a.2.2.isLt⟩⟩

private def successor {V : Type} {color : V → ℕ} (a : Tail color) : Vertex color :=
  if next : offset a + 1 < armLength (color a.1) a.2.1 then
    .inr ⟨a.1, a.2.1, ⟨offset a + 1, next⟩⟩
  else .inr a

private theorem tail_neighbors {V : Type} {G : SimpleGraph V} {color : V → ℕ} (a : Tail color) :
    ∀ p, (graph G color).Adj (.inr a) p → p = predecessor a ∨ p = successor a := by
  rintro (x | p) edge
  · obtain ⟨rfl, zero⟩ : x = a.1 ∧ offset a = 0 := edge
    exact Or.inl (by simp [predecessor, zero])
  · obtain ⟨sameBase, after | before⟩ : tailAdj a p := edge
    · right
      have available : offset a + 1 < armLength (color a.1) a.2.1 := by
        have lengthEqual : armLength (color a.1) a.2.1 = armLength (color p.1) p.2.1 :=
          congrArg (fun base : V × Fin 3 => armLength (color base.1) base.2) sameBase
        rw [after, lengthEqual]
        exact p.2.2.isLt
      unfold successor
      rw [dif_pos available]
      apply congrArg Sum.inr
      exact tail_eq sameBase.symm after.symm
    · left
      have nonzero : offset a ≠ 0 := by omega
      unfold predecessor
      rw [if_neg nonzero]
      apply congrArg Sum.inr
      refine tail_eq ?_ ?_
      · exact sameBase.symm
      · change offset p = offset a - 1
        omega

private def HasThreeNeighbors {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ a b c, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem old_has_three {V : Type} {G : SimpleGraph V} {color : V → ℕ} (x : V) :
    HasThreeNeighbors (graph G color) (.inl x) := by
  let p (arm : Fin 3) : Vertex color := .inr (first color x arm)
  have injective : Function.Injective p := fun a b eq =>
    congrArg (fun t : Tail color => t.2.1) (Sum.inr.inj eq)
  refine ⟨p 0, p 1, p 2, first_neighbor G color x 0, first_neighbor G color x 1,
    first_neighbor G color x 2, injective.ne ?_, injective.ne ?_, injective.ne ?_⟩ <;> decide

private theorem tail_not_three {V : Type} {G : SimpleGraph V} {color : V → ℕ} (a : Tail color) :
    ¬ HasThreeNeighbors (graph G color) (.inr a) := by
  rintro ⟨x, y, z, hx, hy, hz, differentXY, differentXZ, differentYZ⟩
  rcases tail_neighbors a x hx with rfl | rfl <;>
    rcases tail_neighbors a y hy with rfl | rfl <;>
    rcases tail_neighbors a z hz with rfl | rfl <;> contradiction

private theorem three_map {V : Type} {G : SimpleGraph V} (f : GraphAut G) {x : V}
    (three : HasThreeNeighbors G x) : HasThreeNeighbors G (f.val x) := by
  obtain ⟨a, b, c, ea, eb, ec, ab, ac, bc⟩ := three
  exact ⟨f.val a, f.val b, f.val c, (f.property _ _).mpr ea, (f.property _ _).mpr eb,
    (f.property _ _).mpr ec, f.val.injective.ne ab, f.val.injective.ne ac, f.val.injective.ne bc⟩

private theorem maps_old {V : Type} {G : SimpleGraph V} {color : V → ℕ}
    (f : GraphAut (graph G color)) (x : V) : ∃ y, f.val (.inl x) = .inl y := by
  have three := three_map f (old_has_three x)
  cases image : f.val (.inl x) with
  | inl y => exact ⟨y, rfl⟩
  | inr a =>
    rw [image] at three
    exact (tail_not_three a three).elim

private theorem maps_tail {V : Type} {G : SimpleGraph V} {color : V → ℕ}
    (f : GraphAut (graph G color)) (inv : Function.Involutive f.val) (a : Tail color) :
    ∃ b, f.val (.inr a) = .inr b := by
  cases image : f.val (.inr a) with
  | inr b => exact ⟨b, rfl⟩
  | inl y =>
    obtain ⟨z, old⟩ := maps_old f y
    have fixes := inv (.inr a)
    rw [image, old] at fixes
    cases fixes

private def tailGraph {V : Type} (color : V → ℕ) : SimpleGraph (Tail color) :=
  (graph ⊥ color).comap Sum.inr

private theorem first_reaches {V : Type} (color : V → ℕ) (x : V) (arm : Fin 3)
    (n : ℕ) (bound : n < armLength (color x) arm) :
    (tailGraph color).Reachable (first color x arm) ⟨x, arm, ⟨n, bound⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have previous : n < armLength (color x) arm := by omega
    have edge : (tailGraph color).Adj ⟨x, arm, ⟨n, previous⟩⟩ ⟨x, arm, ⟨n + 1, bound⟩⟩ :=
      ⟨rfl, Or.inl rfl⟩
    exact (ih previous).trans edge.reachable

private theorem reachable_iff_base {V : Type} {color : V → ℕ} {a b : Tail color} :
    (tailGraph color).Reachable a b ↔ tailBase a = tailBase b := by
  constructor
  · rw [SimpleGraph.reachable_eq_reflTransGen]
    intro path
    induction path with
    | refl => rfl
    | tail _ edge ih =>
      exact ih.trans (show tailAdj _ _ from edge).1
  · rcases a with ⟨x, i, p⟩
    rcases b with ⟨y, j, q⟩
    intro equal
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (x, i) = (y, j) from equal)
    exact (first_reaches color x i p.val p.isLt).symm.trans (first_reaches color x i q.val q.isLt)

private abbrev TailComponent {V : Type} {color : V → ℕ} (a : Tail color) :=
  {b : Tail color // (tailGraph color).Reachable a b}

private def componentIndex {V : Type} {color : V → ℕ} (a : Tail color) :
    TailComponent a ≃ Fin (armLength (color a.1) a.2.1) := by
  refine
    { toFun := fun b => ⟨offset b.val, ?_⟩
      invFun := fun i => ⟨⟨a.1, a.2.1, i⟩, reachable_iff_base.mpr rfl⟩
      left_inv := ?_
      right_inv := fun _ => rfl }
  · have bases := reachable_iff_base.mp b.property
    have lengths := congrArg (fun base : V × Fin 3 => armLength (color base.1) base.2) bases
    change armLength (color a.1) a.2.1 = armLength (color b.val.1) b.val.2.1 at lengths
    rw [lengths]
    exact b.val.2.2.isLt
  · intro b
    apply Subtype.ext
    have base := reachable_iff_base.mp b.property
    exact tail_eq base rfl

private theorem card_component {V : Type} {color : V → ℕ} (a : Tail color) :
    Nat.card (TailComponent a) = armLength (color a.1) a.2.1 := by
  rw [Nat.card_congr (componentIndex a), Nat.card_fin]

private theorem map_preserves_component_card {V : Type} {color : V → ℕ} (g : Tail color → Tail color)
    (twice : Function.Involutive g)
    (edges : ∀ ⦃a b⦄, (tailGraph color).Adj a b → (tailGraph color).Adj (g a) (g b))
    (a : Tail color) : Nat.card (TailComponent a) = Nat.card (TailComponent (g a)) := by
  let hom : tailGraph color →g tailGraph color := ⟨g, fun h => edges h⟩
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (⟨g, g, twice, twice⟩ : Tail color ≃ Tail color) ?_
  intro b
  change (tailGraph color).Reachable a b ↔ (tailGraph color).Reachable (g a) (g b)
  refine ⟨fun h => h.map hom, fun h => ?_⟩
  have mapped := h.map hom
  change (tailGraph color).Reachable (g (g a)) (g (g b)) at mapped
  rwa [twice a, twice b] at mapped

/-- Restrict an involution to the original vertices and recover their colors from the tail components. -/
theorem restrict_exchange {V : Type} {G : SimpleGraph V} {color : V → ℕ} {u v : V}
    (f : GraphAut (graph G color)) (square : f * f = 1) (exchange : f.val (.inl u) = .inl v) :
    ∃ g : GraphAut G, g * g = 1 ∧ (∀ x, color (g.val x) = color x) ∧ g.val u = v := by
  classical
  have twiceF : Function.Involutive f.val := fun x =>
    congrArg (fun h : GraphAut (graph G color) => h.val x) square
  let oldMap (x : V) := Classical.choose (maps_old f x)
  let tailMap (a : Tail color) := Classical.choose (maps_tail f twiceF a)
  have old_image (x : V) : f.val (.inl x) = .inl (oldMap x) := Classical.choose_spec (maps_old f x)
  have tail_image (a : Tail color) : f.val (.inr a) = .inr (tailMap a) :=
    Classical.choose_spec (maps_tail f twiceF a)
  have twiceOld : Function.Involutive oldMap := by
    intro x
    have e := twiceF (.inl x)
    rw [old_image x, old_image (oldMap x)] at e
    exact Sum.inl.inj e
  have twiceTail : Function.Involutive tailMap := by
    intro a
    have e := twiceF (.inr a)
    rw [tail_image a, tail_image (tailMap a)] at e
    exact Sum.inr.inj e
  have edgesOld (x y : V) : G.Adj (oldMap x) (oldMap y) ↔ G.Adj x y := by
    have e := f.property (.inl x) (.inl y)
    rw [old_image x, old_image y] at e
    exact e
  have edgesTail ⦃a b : Tail color⦄ (edge : (tailGraph color).Adj a b) :
      (tailGraph color).Adj (tailMap a) (tailMap b) := by
    have mapped := (f.property (.inr a) (.inr b)).mpr (show (graph G color).Adj (.inr a) (.inr b) from edge)
    rw [tail_image a, tail_image b] at mapped
    exact mapped
  let g : GraphAut G := ⟨⟨oldMap, oldMap, twiceOld, twiceOld⟩, edgesOld⟩
  have monotoneColor (x : V) : color x ≤ color (oldMap x) := by
    let a := first color x 2
    have edge := (f.property (.inl x) (.inr a)).mpr (first_neighbor G color x 2)
    rw [old_image x, tail_image a] at edge
    have owner : oldMap x = (tailMap a).1 := (show _ ∧ _ from edge).1
    have card := map_preserves_component_card tailMap twiceTail edgesTail a
    rw [card_component, card_component] at card
    change armLength (color x) 2 = armLength (color (tailMap a).1) (tailMap a).2.1 at card
    have long : armLength (color x) 2 = color x + 3 := by simp [armLength]
    have upper := armLength_le_long (color (tailMap a).1) (tailMap a).2.1
    have same := congrArg color owner
    omega
  refine ⟨g, Subtype.ext (Equiv.ext twiceOld), ?_, Sum.inl.inj ((old_image u).symm.trans exchange)⟩
  intro x
  have inverse := monotoneColor (oldMap x)
  rw [twiceOld x] at inverse
  exact Nat.le_antisymm inverse (monotoneColor x)

private def liftTail {V : Type} {color : V → ℕ} (g : V → V) (respect : ∀ x, color (g x) = color x)
    (a : Tail color) : Tail color :=
  ⟨g a.1, a.2.1, ⟨offset a, by rw [respect]; exact a.2.2.isLt⟩⟩

/-- Extend a color-preserving involution by mapping each attached path to the corresponding path. -/
theorem extend_exchange {V : Type} {G : SimpleGraph V} {color : V → ℕ} {u v : V}
    (g : GraphAut G) (square : g * g = 1) (respect : ∀ x, color (g.val x) = color x)
    (exchange : g.val u = v) :
    ∃ f : GraphAut (graph G color), f * f = 1 ∧ f.val (.inl u) = .inl v := by
  let lift : Vertex color → Vertex color := Sum.map g.val (liftTail g.val respect)
  have twiceG : Function.Involutive g.val := fun x => congrArg (fun f : GraphAut G => f.val x) square
  have twice : Function.Involutive lift := by
    rintro (x | a)
    · exact congrArg Sum.inl (twiceG x)
    · apply congrArg Sum.inr
      apply tail_eq
      · exact congrArg (fun x => (x, a.2.1)) (twiceG a.1)
      · rfl
  have preserves (x y : Vertex color) : (graph G color).Adj (lift x) (lift y) ↔ (graph G color).Adj x y := by
    rcases x with x | a <;> rcases y with y | b
    · exact g.property x y
    · change (g.val x = g.val b.1 ∧ offset b = 0) ↔ (x = b.1 ∧ offset b = 0)
      rw [g.val.injective.eq_iff]
    · change (g.val y = g.val a.1 ∧ offset a = 0) ↔ (y = a.1 ∧ offset a = 0)
      rw [g.val.injective.eq_iff]
    · change tailAdj (liftTail g.val respect a) (liftTail g.val respect b) ↔ tailAdj a b
      simp only [tailAdj, tailBase, liftTail, Prod.mk.injEq, g.val.injective.eq_iff]
      rfl
  let f : GraphAut (graph G color) := ⟨⟨lift, lift, twice, twice⟩, preserves⟩
  exact ⟨f, Subtype.ext (Equiv.ext twice), congrArg Sum.inl exchange⟩

theorem exchange_iff {V : Type} {G : SimpleGraph V} (color : V → ℕ) (u v : V) :
    (∃ f : GraphAut (graph G color), f * f = 1 ∧ f.val (.inl u) = .inl v) ↔
    ∃ g : GraphAut G, g * g = 1 ∧ (∀ x, color (g.val x) = color x) ∧ g.val u = v := by
  exact ⟨fun ⟨f, square, exchange⟩ => restrict_exchange f square exchange,
    fun ⟨g, square, respect, exchange⟩ => extend_exchange g square respect exchange⟩

instance {V : Type} [Fintype V] (color : V → ℕ) : Fintype (Tail color) := by
  unfold Tail
  infer_instance

theorem connected {V : Type} {G : SimpleGraph V} (color : V → ℕ) (hG : G.Connected) :
    (graph G color).Connected := by
  obtain ⟨root, reaches⟩ := (SimpleGraph.connected_iff_exists_forall_reachable G).mp hG
  let hom : G →g graph G color := ⟨Sum.inl, fun h => h⟩
  let includeTail : tailGraph color →g graph G color := ⟨Sum.inr, fun h => h⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨.inl root, ?_⟩
  rintro (x | ⟨x, arm, i⟩)
  · exact (reaches x).map hom
  · have oldPath := (reaches x).map hom
    have rootEdge := (first_neighbor G color x arm).reachable
    have tailPath := (first_reaches color x arm i.val i.isLt).map includeTail
    exact oldPath.trans (rootEdge.trans tailPath)

private theorem old_degree_bound {V : Type} [Finite V] {G : SimpleGraph V} {color : V → ℕ} (x : V) :
    ((graph G color).neighborSet (.inl x)).ncard ≤ (G.neighborSet x).ncard + 3 := by
  let Keys := G.neighborSet x ⊕ Fin 3
  let encode (p : (graph G color).neighborSet (.inl x)) : Keys := by
    rcases p with ⟨y, edge⟩
    rcases y with y | a
    · exact .inl ⟨y, edge⟩
    · exact .inr a.2.1
  let decode : Keys → Vertex color
    | .inl y => .inl y.val
    | .inr arm => .inr (first color x arm)
  have retraction (p : (graph G color).neighborSet (.inl x)) : decode (encode p) = p.val := by
    rcases p with ⟨y, edge⟩
    rcases y with y | a
    · rfl
    · obtain ⟨owner, atStart⟩ : x = a.1 ∧ offset a = 0 := edge
      change Sum.inr (first color x a.2.1) = Sum.inr a
      apply congrArg Sum.inr
      exact tail_eq (congrArg (fun owner => (owner, a.2.1)) owner) atStart.symm
  have injective : Function.Injective encode := by
    intro y z equal
    apply Subtype.ext
    simpa only [retraction] using congrArg decode equal
  simpa only [Keys, Nat.card_sum, Nat.card_fin, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective encode injective

theorem degree_bound {V : Type} [Finite V] {G : SimpleGraph V} (color : V → ℕ) (d : ℕ)
    (bounded : ∀ x, (G.neighborSet x).ncard ≤ d) (x : Vertex color) :
    ((graph G color).neighborSet x).ncard ≤ d + 3 := by
  rcases x with x | a
  · exact (old_degree_bound x).trans (Nat.add_le_add_right (bounded x) 3)
  · have subset : (graph G color).neighborSet (.inr a) ⊆ ({predecessor a, successor a} : Set (Vertex color)) := by
      intro y adjacent
      simpa using tail_neighbors a y adjacent
    have pairBound : ({predecessor a, successor a} : Set (Vertex color)).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le (predecessor a) ({successor a} : Set (Vertex color))
    exact (Set.ncard_le_ncard subset).trans (pairBound.trans (by omega))

end RSGPaper.VIGColorRemoval

/- From Work_VIGSubdivision.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGSubdivision

open RSGRecognition

private def incidenceAdj {V : Type} {G : SimpleGraph V} : Index G → Index G → Prop
  | .inl x, .inr edge => x ∈ edge.val
  | .inr edge, .inl x => x ∈ edge.val
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- The graph obtained by subdividing every edge once. -/
def subdivision {V : Type} (G : SimpleGraph V) : SimpleGraph (Index G) where
  Adj := incidenceAdj
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

private def edgeOf {V : Type} {G : SimpleGraph V} {x y : V} (edge : G.Adj x y) : G.edgeSet :=
  ⟨s(x, y), edge⟩

private theorem edgeRepresentation {V : Type} (edge : Sym2 V) : ∃ a b, edge = s(a, b) :=
  edge.inductionOn (fun a b => ⟨a, b, rfl⟩)

private noncomputable def liftWalk {V : Type} {G : SimpleGraph V} {x y : V} (path : G.Walk x y) :
    (subdivision G).Walk (.inl x) (.inl y) := by
  induction path with
  | nil => exact .nil
  | @cons x y z edge path ih =>
    have first : (subdivision G).Adj (.inl x) (.inr (edgeOf edge)) := Sym2.mem_mk_left x y
    have second : (subdivision G).Adj (.inr (edgeOf edge)) (.inl y) := Sym2.mem_mk_right x y
    exact .cons first (.cons second ih)

theorem subdivision_connected {V : Type} {G : SimpleGraph V} (connected : G.Connected) :
    (subdivision G).Connected := by
  obtain ⟨root⟩ := connected.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := subdivision G)).mpr
  refine ⟨.inl root, ?_⟩
  have oldReached (x : V) : (subdivision G).Reachable (.inl root) (.inl x) := by
    obtain ⟨walk⟩ := connected root x
    exact (liftWalk walk).reachable
  rintro (x | edge)
  · exact oldReached x
  · obtain ⟨x, y, representation⟩ := edgeRepresentation edge.val
    have adjacent : (subdivision G).Adj (.inl x) (.inr edge) := by
      change x ∈ edge.val
      rw [representation]
      exact Sym2.mem_mk_left x y
    exact (oldReached x).trans adjacent.reachable

def subdivisionColor {V : Type} (G : SimpleGraph V) : (subdivision G).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun x => match x with | .inl _ => 0 | .inr _ => 1) (by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact h.elim
    · change (0 : Fin 2) ≠ 1
      decide
    · change (1 : Fin 2) ≠ 0
      decide
    · exact h.elim)

theorem subdivision_degree_bound {V : Type} [Finite V] {G : SimpleGraph V} (d : ℕ)
    (bounded : ∀ x, (G.neighborSet x).ncard ≤ d) (x : Index G) :
    ((subdivision G).neighborSet x).ncard ≤ max d 2 := by
  classical
  rcases x with x | edge
  · let correspondence : (subdivision G).neighborSet (.inl x) ≃ G.incidenceSet x :=
      { toFun := fun p => by
          rcases p with ⟨node | edge, adjacent⟩
          · exact adjacent.elim
          · exact ⟨edge.val, edge.property, adjacent⟩
        invFun := fun p => ⟨.inr ⟨p.val, p.property.1⟩, p.property.2⟩
        left_inv := by
          rintro ⟨node | edge, adjacent⟩
          · exact adjacent.elim
          · rfl
        right_inv := fun _ => rfl }
    have equal := Nat.card_congr (correspondence.trans (G.incidenceSetEquivNeighborSet x))
    simp only [Nat.card_coe_set_eq] at equal
    rw [equal]
    exact (bounded x).trans (le_max_left d 2)
  · obtain ⟨a, b, endpoints⟩ := edgeRepresentation edge.val
    let left : Index G := .inl a
    let right : Index G := .inl b
    have subset : (subdivision G).neighborSet (.inr edge) ⊆ ({left, right} : Set (Index G)) := by
      rintro (x | e) adjacency
      · change x ∈ edge.val at adjacency
        rw [endpoints, Sym2.mem_iff] at adjacency
        rcases adjacency with rfl | rfl
        · exact Set.mem_insert left _
        · exact Set.mem_insert_of_mem _ rfl
      · exact adjacency.elim
    have pair : ({left, right} : Set (Index G)).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le left ({right} : Set (Index G))
    exact (Set.ncard_le_ncard subset).trans (pair.trans (le_max_right d 2))

private theorem involutive_of_square {V : Type} {G : SimpleGraph V} (g : GraphAut G)
    (square : g * g = 1) : Function.Involutive g.val :=
  fun x => congrArg (fun a : GraphAut G => a.val x) square

private theorem exchange_of_map {V : Type} {G : SimpleGraph V} {u v : V}
    (f : V → V) (inv : Function.Involutive f) (adj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y)
    (exchange : f u = v) : ∃ g : GraphAut G, g * g = 1 ∧ g.val u = v := by
  let result : GraphAut G := ⟨⟨f, f, inv, inv⟩, adj⟩
  exact ⟨result, Subtype.ext (Equiv.ext inv), exchange⟩

private theorem incidence_image {V : Type} {G : SimpleGraph V} (g : GraphAut G) (x : V) (e : G.edgeSet) :
    g.val x ∈ (edgeImage G g e).val ↔ x ∈ e.val := by
  change g.val x ∈ Sym2.map g.val e.val ↔ x ∈ e.val
  rw [Sym2.mem_map]
  exact ⟨fun ⟨y, h, eq⟩ => (g.val.injective eq) ▸ h, fun h => ⟨x, h, rfl⟩⟩

theorem subdivision_exchange_of_exchange {V : Type} {G : SimpleGraph V} {u v : V}
    (g : GraphAut G) (square : g * g = 1) (exchange : g.val u = v) :
    ∃ f : GraphAut (subdivision G), f * f = 1 ∧ f.val (.inl u) = .inl v := by
  have inv := involutive_of_square g square
  let map := Sum.map g.val (edgeImage G g)
  have sideInv : Function.Involutive map := by
    rintro (x | e)
    · exact congrArg Sum.inl (inv x)
    · apply congrArg Sum.inr
      apply Subtype.ext
      change Sym2.map g.val (Sym2.map g.val e.val) = e.val
      rw [Sym2.map_map, show (g.val ∘ g.val : V → V) = id from funext inv, Sym2.map_id]
      rfl
  refine exchange_of_map map sideInv ?_ (congrArg Sum.inl exchange)
  rintro (x | e) (y | f)
  · rfl
  · exact incidence_image g x f
  · exact incidence_image g y e
  · rfl

private def side {V : Type} {G : SimpleGraph V} : Index G → Bool
  | .inl _ => false
  | .inr _ => true

private theorem adjacent_opposite {V : Type} {G : SimpleGraph V} {x y : Index G}
    (edge : (subdivision G).Adj x y) : side y = !side x := by
  rcases x with x | e <;> rcases y with y | f
  · exact edge.elim
  · rfl
  · rfl
  · exact edge.elim

private theorem keeps_sides {V : Type} {G : SimpleGraph V} {u v : V} (connected : G.Connected)
    (f : GraphAut (subdivision G)) (exchange : f.val (.inl u) = .inl v) (x : Index G) :
    side (f.val x) = side x := by
  have reach := subdivision_connected connected (.inl u) x
  rw [SimpleGraph.reachable_eq_reflTransGen] at reach
  induction reach with
  | refl => rw [exchange]; rfl
  | tail path edge ih =>
    rw [adjacent_opposite ((f.property _ _).mpr edge), adjacent_opposite edge, ih]

theorem exchange_of_subdivision_exchange {V : Type} {G : SimpleGraph V} {u v : V}
    (connected : G.Connected) (f : GraphAut (subdivision G)) (square : f * f = 1)
    (exchange : f.val (.inl u) = .inl v) : ∃ g : GraphAut G, g * g = 1 ∧ g.val u = v := by
  classical
  have oldImage (x : V) : ∃ y : V, f.val (.inl x) = .inl y := by
    cases h : f.val (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr e =>
      have preserves := keeps_sides connected f exchange (.inl x)
      rw [h] at preserves
      exact Bool.noConfusion preserves
  have edgeImage' (edge : G.edgeSet) : ∃ image : G.edgeSet, f.val (.inr edge) = .inr image := by
    cases h : f.val (.inr edge) with
    | inl y =>
      have preserves := keeps_sides connected f exchange (.inr edge)
      rw [h] at preserves
      exact Bool.noConfusion preserves
    | inr image => exact ⟨image, rfl⟩
  let g (x : V) := Classical.choose (oldImage x)
  have g_spec (x : V) : f.val (.inl x) = .inl (g x) := Classical.choose_spec (oldImage x)
  have inv : Function.Involutive g := by
    intro x
    apply Sum.inl.inj
    rw [← g_spec, ← g_spec, involutive_of_square f square]
  have preserves (x y : V) (edge : G.Adj x y) : G.Adj (g x) (g y) := by
    obtain ⟨image, h⟩ := edgeImage' (edgeOf edge)
    have first : (subdivision G).Adj (.inl x) (.inr (edgeOf edge)) := Sym2.mem_mk_left x y
    have second : (subdivision G).Adj (.inl y) (.inr (edgeOf edge)) := Sym2.mem_mk_right x y
    have firstImage := (f.property _ _).mpr first
    have secondImage := (f.property _ _).mpr second
    rw [g_spec, h] at firstImage secondImage
    have valuesDistinct := inv.injective.ne edge.ne
    have represented := (Sym2.mem_and_mem_iff valuesDistinct).mp ⟨firstImage, secondImage⟩
    have actual := image.property
    rw [represented] at actual
    exact actual
  apply exchange_of_map g inv _ (Sum.inl.inj ((g_spec u).symm.trans exchange))
  intro x y
  constructor
  · intro edge
    have pulled := preserves (g x) (g y) edge
    rw [inv x, inv y] at pulled
    exact pulled
  · exact preserves x y

end RSGPaper.VIGSubdivision

/- From Work_VIGStripProperties.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGStrip

/-- Connectedness passes to the two-copy graph and to the attached strips. -/
theorem stripGraph_connected {V : Type} {G : SimpleGraph V} (u v : V) (d : ℕ)
    (connected : G.Connected) (noIsolated : ∀ x, ∃ y, G.Adj x y) :
    (stripGraph G u v d).Connected := by
  let J := stripGraph G u v d
  let embed : G →g J := ⟨fun x => .inl (false, x), fun edge => edge⟩
  have toOld (x : V) (layer : Bool) : J.Reachable (.inl (false, u)) (.inl (layer, x)) := by
    have base := (connected u x).map embed
    obtain ⟨y, edge⟩ := noIsolated x
    have first : J.Adj (.inl (false, x)) (.inl (false, y)) := edge
    have second : J.Adj (.inl (false, y)) (.inl (layer, x)) := edge.symm
    exact base.trans (first.reachable.trans second.reachable)
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := J)).mpr
  refine ⟨.inl (false, u), ?_⟩
  rintro (⟨layer, x⟩ | strip)
  · exact toOld x layer
  · have edge : J.Adj (.inl (strip.1, u)) (.inr strip) := ⟨rfl, Or.inl rfl⟩
    exact (toOld u strip.1).trans edge.reachable

/-- The two endpoints lie in the same color class before the strips are added. -/
theorem stripGraph_bipartite {V : Type} {G : SimpleGraph V} {u v : V} (d : ℕ)
    (color : G.Coloring (Fin 2)) (same : color u = color v) :
    (stripGraph G u v d).IsBipartite := by
  let opposite : Fin 2 := if color u = 0 then 1 else 0
  have different : color u ≠ opposite := by
    by_cases h : color u = 0 <;> simp [opposite, h]
  let newColor : Vertex V d → Fin 2
    | .inl x => color x.2
    | .inr _ => opposite
  refine ⟨SimpleGraph.Coloring.mk newColor ?_⟩
  intro x y adjacency
  rcases x with x | x <;> rcases y with y | y
  · exact color.map_rel' adjacency
  · obtain ⟨_, xAt | xAt⟩ : x.1 = y.1 ∧ (x.2 = u ∨ x.2 = v) := adjacency
    · simpa only [newColor, xAt] using different
    · simpa only [newColor, xAt, ← same] using different
  · obtain ⟨_, yAt | yAt⟩ : y.1 = x.1 ∧ (y.2 = u ∨ y.2 = v) := adjacency
    · simpa only [newColor, yAt] using different.symm
    · simpa only [newColor, yAt, ← same] using different.symm
  · exact adjacency.elim

/-- The maximum degree is at most twice the old bound plus the strip size. -/
theorem stripGraph_degree_bound {V : Type} [Finite V] {G : SimpleGraph V} (u v : V) (d : ℕ)
    (bounded : ∀ x, (G.neighborSet x).ncard ≤ d) (vertex : Vertex V d) :
    ((stripGraph G u v d).neighborSet vertex).ncard ≤ 4 * d + 2 := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let J := stripGraph G u v d
  change (J.neighborSet vertex).ncard ≤ _
  rcases vertex with old | strip
  · let possible := (Bool × G.neighborSet old.2) ⊕ (Bool × Fin (d + 1))
    let encode (p : J.neighborSet (.inl old)) : possible := by
      rcases p with ⟨x | s, edge⟩
      · exact .inl (x.1, ⟨x.2, edge⟩)
      · exact .inr s.2
    let decode : possible → Vertex V d
      | .inl x => .inl (x.1, x.2.val)
      | .inr s => .inr (old.1, s)
    have decode_encode (p : J.neighborSet (.inl old)) : decode (encode p) = p.val := by
      rcases p with ⟨x | s, edge⟩
      · rfl
      · change old.1 = s.1 ∧ (old.2 = u ∨ old.2 = v) at edge
        change (.inr (old.1, s.2) : Vertex V d) = .inr s
        rw [edge.1]
    have encode_injective : Function.Injective encode := by
      intro a b h
      apply Subtype.ext
      simpa only [decode_encode] using congrArg decode h
    have bound := Nat.card_le_card_of_injective encode encode_injective
    have two : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    simp only [possible, Nat.card_sum, Nat.card_prod, two, Nat.card_fin, Nat.card_coe_set_eq] at bound
    have baseBound := bounded old.2
    omega
  · let left : Vertex V d := .inl (strip.1, u)
    let right : Vertex V d := .inl (strip.1, v)
    have subset : J.neighborSet (.inr strip) ⊆ ({left, right} : Set (Vertex V d)) := by
      rintro (⟨layer, x⟩ | other) edge
      · obtain ⟨rfl, rfl | rfl⟩ : layer = strip.1 ∧ (x = u ∨ x = v) := edge
        · exact Set.mem_insert left _
        · exact Set.mem_insert_of_mem _ rfl
      · exact edge.elim
    have bound := Set.ncard_le_ncard subset
    have pairBound : ({left, right} : Set (Vertex V d)).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le left ({right} : Set (Vertex V d))
    omega

end RSGPaper.VIGStrip

/- From Work_VIGTransportGraph.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGSubdivision

open RSGRecognition

/-- Subdivide before adding the strips, so the designated vertices share a color class. -/
def transportGraph {V : Type} (G : SimpleGraph V) (u v : V) (d : ℕ) :
    SimpleGraph (VIGStrip.Vertex (Index G) (max d 2)) :=
  VIGStrip.stripGraph (subdivision G) (.inl u) (.inl v) (max d 2)

theorem transportGraph_spec {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} (d : ℕ)
    (connected : G.Connected) (distinct : u ≠ v) (bounded : ∀ x, (G.neighborSet x).ncard ≤ d) :
    (transportGraph G u v d).Connected ∧ (transportGraph G u v d).IsBipartite ∧
      (∀ x, ((transportGraph G u v d).neighborSet x).ncard ≤ 4 * max d 2 + 2) ∧
      (IsVIG (transportGraph G u v d) ↔ ∃ g : GraphAut G, g * g = 1 ∧ g.val u = v) := by
  letI : Finite (Sym2 V) := Finite.of_surjective (fun p : V × V => s(p.1, p.2)) (by
    intro edge
    exact edge.inductionOn (fun a b => ⟨(a, b), rfl⟩))
  letI : Nontrivial (Index G) := ⟨⟨.inl u, .inl v, fun same => distinct (Sum.inl.inj same)⟩⟩
  have subdivConnected := subdivision_connected connected
  have noIsolated : ∀ x, ∃ y, (subdivision G).Adj x y :=
    subdivConnected.preconnected.exists_adj_of_nontrivial
  have subdivBound := subdivision_degree_bound d bounded
  have sameSide : subdivisionColor G (.inl u) = subdivisionColor G (.inl v) := rfl
  refine ⟨VIGStrip.stripGraph_connected _ _ _ subdivConnected noIsolated,
    VIGStrip.stripGraph_bipartite _ (subdivisionColor G) sameSide,
    VIGStrip.stripGraph_degree_bound _ _ _ subdivBound, ?_⟩
  have reduced := VIGStrip.stripGraph_isVIG_iff (G := subdivision G)
    (u := .inl u) (v := .inl v) (max d 2) (fun same => distinct (Sum.inl.inj same))
    (fun impossible => impossible) noIsolated subdivBound
  rw [transportGraph, reduced]
  constructor
  · rintro ⟨f, square, exchange⟩
    exact exchange_of_subdivision_exchange connected f square exchange
  · rintro ⟨g, square, exchange⟩
    exact subdivision_exchange_of_exchange g square exchange

end RSGPaper.VIGSubdivision

/- From Work_VIGFormulaGraph.lean. -/

set_option autoImplicit false

namespace RSGPaper.VIGFormulaGadget

open RSGRecognition RSGPaper.VIGClauseConstraints RSGPaper.VIGColoredGadget

def labelCode (a : RawLabel) : ℕ :=
  (a.1 0).val + 2 * (a.1 1).val + 4 * (a.1 2).val + 8 * (a.1 3).val + 16 * a.2.val

theorem labelCode_lt (a : RawLabel) : labelCode a < 32 := by
  have h0 := (a.1 0).val_lt
  have h1 := (a.1 1).val_lt
  have h2 := (a.1 2).val_lt
  have h3 := (a.1 3).val_lt
  have h4 := a.2.val_lt
  unfold labelCode
  omega

theorem labelCode_injective : Function.Injective labelCode := by
  intro a b equal
  have ha0 := (a.1 0).val_lt
  have ha1 := (a.1 1).val_lt
  have ha2 := (a.1 2).val_lt
  have ha3 := (a.1 3).val_lt
  have ha4 := a.2.val_lt
  have hb0 := (b.1 0).val_lt
  have hb1 := (b.1 1).val_lt
  have hb2 := (b.1 2).val_lt
  have hb3 := (b.1 3).val_lt
  have hb4 := b.2.val_lt
  unfold labelCode at equal
  apply Prod.ext
  · funext i
    fin_cases i <;> apply ZMod.val_injective 2
    · change (a.1 0).val = (b.1 0).val
      omega
    · change (a.1 1).val = (b.1 1).val
      omega
    · change (a.1 2).val = (b.1 2).val
      omega
    · change (a.1 3).val = (b.1 3).val
      omega
  · apply ZMod.val_injective 2
    omega

def blockCode (F : Formula) (j : Block F) : ℕ := 2 * j.1.val + j.2.toNat

theorem blockCode_injective (F : Formula) : Function.Injective (blockCode F) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ same
  change 2 * i.val + b.toNat = 2 * j.val + c.toNat at same
  have bBound := b.toNat_lt
  have cBound := c.toNat_lt
  have sameIndex : i.val = j.val := by omega
  have sameBranch : b.toNat = c.toNat := by omega
  exact Prod.ext (Fin.ext sameIndex) (by cases b <;> cases c <;> simp_all)

private def colorParts {J : Type} : Color J → J × Fin 69
  | .element j => (j, 0)
  | .arcStart j h => (j, ⟨1 + labelCode h, by have := labelCode_lt h; omega⟩)
  | .arcEnd j h => (j, ⟨33 + labelCode h, by have := labelCode_lt h; omega⟩)
  | .port j slot => (j, ⟨65 + slot.val, by have := slot.isLt; omega⟩)

private theorem colorParts_injective {J : Type} : Function.Injective (colorParts (J := J)) := by
  have bound (c : Color J) : match c with
    | .element _ => True
    | .arcStart _ h | .arcEnd _ h => labelCode h < 32
    | .port _ slot => slot.val < 4 := by
    cases c with
    | element _ => trivial
    | arcStart _ h | arcEnd _ h => exact labelCode_lt h
    | port _ slot => exact slot.isLt
  intro a b equal
  have block := congrArg Prod.fst equal
  have tag := congrArg (fun p : J × Fin 69 => p.2.val) equal
  have boundA := bound a
  have boundB := bound b
  cases a <;> cases b <;> simp only [colorParts] at block tag
  all_goals try subst_vars
  all_goals try rfl
  all_goals try first
    | congr 1
      apply labelCode_injective
      omega
    | congr 1
      apply Fin.ext
      omega
  all_goals
    try simp only [Fin.val_zero] at tag
    omega

def colorCode (F : Formula) (c : Color (Block F)) : ℕ :=
  69 * blockCode F (colorParts c).1 + (colorParts c).2.val

theorem colorCode_injective (F : Formula) : Function.Injective (colorCode F) := by
  intro a b same
  unfold colorCode at same
  have aBound := (colorParts a).2.isLt
  have bBound := (colorParts b).2.isLt
  apply colorParts_injective
  exact Prod.ext (blockCode_injective F (by omega)) (Fin.ext (by omega))

abbrev wiring (F : Formula) := follows (wire F) (occurrenceRank F)

def coloredGraph (F : Formula) : SimpleGraph (Point (Block F)) :=
  VIGColoredGadget.graph (forms F) (wiring F) (follows_irrefl _ _)

def vertexColor (F : Formula) (p : Point (Block F)) : ℕ := colorCode F (color p)

@[simp] theorem vertexColor_element (F : Formula) (j : Block F) (a : RawLabel) :
    vertexColor F (.element j a) = 69 * blockCode F j := by simp [vertexColor, color, colorCode, colorParts]

@[simp] theorem vertexColor_arcStart (F : Formula) (j : Block F) (a h : RawLabel) :
    vertexColor F (.arcStart j a h) = 69 * blockCode F j + (1 + labelCode h) := rfl

@[simp] theorem vertexColor_arcEnd (F : Formula) (j : Block F) (a h : RawLabel) :
    vertexColor F (.arcEnd j a h) = 69 * blockCode F j + (33 + labelCode h) := rfl

@[simp] theorem vertexColor_port (F : Formula) (j : Block F) (slot : Fin 4) (value : Bit) :
    vertexColor F (.port j slot value) = 69 * blockCode F j + (65 + slot.val) := rfl

def uncoloredGraph (F : Formula) : SimpleGraph (VIGColorRemoval.Vertex (vertexColor F)) :=
  VIGColorRemoval.graph (coloredGraph F) (vertexColor F)

def markerPort (F : Formula) (chosen : ClauseIndex F) (value : Bit) : Point (Block F) :=
  .port (chosen, false) 0 value

abbrev ReductionVertex (F : Formula) := VIGStrip.Vertex (Index (uncoloredGraph F)) 71

/-- The connected, bipartite, bounded-degree graph used by the reduction. -/
def reductionGraph (F : Formula) (chosen : ClauseIndex F) : SimpleGraph (ReductionVertex F) :=
  VIGSubdivision.transportGraph (uncoloredGraph F)
    (.inl (markerPort F chosen 0)) (.inl (markerPort F chosen 1)) 71

theorem reductionGraph_spec (F : Formula) (chosen : ClauseIndex F) :
    (reductionGraph F chosen).Connected ∧ (reductionGraph F chosen).IsBipartite ∧
    (∀ x, ((reductionGraph F chosen).neighborSet x).ncard ≤ 286) ∧
    (IsVIG (reductionGraph F chosen) ↔ Satisfiable F) := by
  have wiringSpec := follows_sync (wire F) (occurrenceRank F) (occurrenceRank_injective F)
  have colorConnected : (coloredGraph F).Connected :=
    gadget_connected (chosen, false) (fun j => wiringSpec.connects _ _ (by
      rcases j with ⟨j, branch⟩
      cases branch <;> rfl))
  have colorBound : ∀ x, ((coloredGraph F).neighborSet x).ncard ≤ 68 :=
    gadget_degree_bound (follows_card_le_two (wire F) (occurrenceRank F) (occurrenceRank_injective F))
  have distinct : (Sum.inl (markerPort F chosen 0) : VIGColorRemoval.Vertex (vertexColor F)) ≠
      .inl (markerPort F chosen 1) := by
    intro same
    have equal := (Point.port.inj (Sum.inl.inj same)).2.2
    exact zero_ne_one equal
  have h := VIGSubdivision.transportGraph_spec (G := uncoloredGraph F) 71
    (VIGColorRemoval.connected (vertexColor F) colorConnected) distinct
    (VIGColorRemoval.degree_bound (vertexColor F) 68 colorBound)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  refine (VIGColorRemoval.exchange_iff (G := coloredGraph F) (vertexColor F) _ _).trans ?_
  have formula := formula_iff_coloredExchange F chosen (wiring F) (follows_irrefl _ _) wiringSpec
  refine Iff.trans ?_ formula.symm
  constructor
  · rintro ⟨f, square, respect, exchange⟩
    exact ⟨f, square, fun x => colorCode_injective F (respect x), exchange⟩
  · rintro ⟨f, square, respect, exchange⟩
    exact ⟨f, square, fun x => congrArg (colorCode F) (respect x), exchange⟩

end RSGPaper.VIGFormulaGadget

/- From Work_VIGSATParser.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

abbrev Triple := Literal × Literal × Literal
abbrev Clauses := List Triple

def toClause (t : Triple) : Clause := ![t.1, t.2.1, t.2.2]
def toFormula (cs : Clauses) : Formula := cs.map toClause

def fromClause (c : Clause) : Triple := (c 0, c 1, c 2)
def fromFormula (F : Formula) : Clauses := F.map fromClause

@[simp] theorem toClause_fromClause (c : Clause) : toClause (fromClause c) = c := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem toFormula_fromFormula (F : Formula) : toFormula (fromFormula F) = F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change toClause (fromClause c) :: toFormula (fromFormula cs) = c :: cs
    rw [toClause_fromClause, ih]

def readLiteral (w : RSGRecognition.Word) : Literal × RSGRecognition.Word :=
  let number := QMCNumericRuntime.readNat w.tail
  ((number.1, w.head?.getD false), number.2)

def readClause (w : RSGRecognition.Word) : Triple × RSGRecognition.Word :=
  let a := readLiteral w
  let b := readLiteral a.2
  let c := readLiteral b.2
  ((a.1, b.1, c.1), c.2)

def renderLiteral (l : Literal) : RSGRecognition.Word :=
  l.2 :: ((l.1.bits.map (fun _ => true)) ++ false :: l.1.bits)

def renderClause (c : Triple) : RSGRecognition.Word :=
  renderLiteral c.1 ++ renderLiteral c.2.1 ++ renderLiteral c.2.2

def renderFormula (cs : Clauses) : RSGRecognition.Word := cs.flatMap renderClause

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

private theorem readLiteral_rest_length (w : RSGRecognition.Word) : (readLiteral w).2.length ≤ w.length :=
  (QMCNumericRuntime.readNat_rest_length w.tail).trans (by simp)

private theorem readClause_rest_length (w : RSGRecognition.Word) : (readClause w).2.length ≤ w.length :=
  (readLiteral_rest_length _).trans ((readLiteral_rest_length _).trans (readLiteral_rest_length _))

abbrev ParseState := RSGRecognition.Word × Clauses

def step (state : ParseState) (_ : Bool) : ParseState :=
  if state.1.isEmpty then state
  else let c := readClause state.1; (c.2, c.1 :: state.2)

def parse (w : RSGRecognition.Word) : Clauses :=
  (w.foldl step (w, [])).2.reverse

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

def canonical (w : RSGRecognition.Word) : Bool := renderFormula (parse w) == w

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

@[fun_prop] theorem list_all_poly {A B : Type} [Coding A] [Coding B] [Inhabited B]
    {p : A → B → Bool} {as : A → List B}
    (test : Poly (fun x : A × B => p x.1 x.2)) (items : Poly as) :
    Poly (fun x => (as x).all (p x)) :=
  ⟨((PolyProgram.identity enc).fanout items.program).comp (test.program.listAllWith default)⟩

@[fun_prop] theorem boolEq_poly : Poly (fun x : Bool × Bool => x.1 == x.2) :=
  ⟨PolyProgram.boolEq.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

@[fun_prop] theorem bits_poly : Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop] private theorem readLiteral_poly : Poly readLiteral := by
  unfold readLiteral
  fun_prop

@[fun_prop] private theorem readClause_poly : Poly readClause := by
  unfold readClause
  fun_prop

@[fun_prop] private theorem step_poly : Poly (fun p : ParseState × Bool => step p.1 p.2) := by
  unfold step
  fun_prop

private noncomputable def clauseBound : Polynomial ℕ := readClause_poly.program.sizeBound.comp (3 * X)

private theorem clause_width (w : RSGRecognition.Word) : (enc (readClause w).1).length ≤ clauseBound.eval w.length := by
  have bound := readClause_poly.program.length_bound w
  change (encodePair enc (encodeList encodeBool) (readClause w)).length ≤
    readClause_poly.program.sizeBound.eval (encodeList encodeBool w).length at bound
  simp only [encodePair_length, booleanList_encoding_length] at bound
  simp only [clauseBound, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

private theorem fold_bounds (fuel : RSGRecognition.Word) (w : RSGRecognition.Word) (cs : Clauses) :
    (fuel.foldl step (w, cs)).1.length ≤ w.length ∧
    (enc (fuel.foldl step (w, cs)).2).length ≤ (enc cs).length +
      fuel.length * (2 * clauseBound.eval w.length + 1) := by
  induction fuel generalizing w cs with
  | nil => simp
  | cons b fuel ih =>
    simp only [List.foldl_cons, step, List.length_cons]
    split
    · have h := ih w cs
      have larger : fuel.length * (2 * clauseBound.eval w.length + 1) ≤
          (fuel.length + 1) * (2 * clauseBound.eval w.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact ⟨h.1, h.2.trans (by omega)⟩
    · have hr := readClause_rest_length w
      have h := ih (readClause w).2 ((readClause w).1 :: cs)
      have monotone := polynomial_eval_mono clauseBound hr
      have appendWidth := clause_width w
      have compare : fuel.length * (2 * clauseBound.eval (readClause w).2.length + 1) ≤
          fuel.length * (2 * clauseBound.eval w.length + 1) := Nat.mul_le_mul_left _ (by omega)
      refine ⟨h.1.trans hr, h.2.trans ?_⟩
      change (encodeList enc ((readClause w).1 :: cs)).length + _ ≤ (encodeList enc cs).length + _
      simp only [EncodedList.cons_length, Nat.add_mul, one_mul]
      omega

private noncomputable def foldBound : Polynomial ℕ :=
  X + X * (2 * clauseBound + 1)

private theorem fold_size (as : RSGRecognition.Word) (b : ParseState) (pre suf : RSGRecognition.Word)
    (parts : as = pre ++ suf) :
    (enc (pre.foldl step b)).length ≤ foldBound.eval (encodePair (encodeList encodeBool) enc (as, b)).length := by
  let N := (encodePair (encodeList encodeBool) enc (as, b)).length
  have pair_length (s : ParseState) : (enc s).length = 6 * s.1.length + 1 + (enc s.2).length := by
    change (encodePair (encodeList encodeBool) enc s).length = _
    simp only [encodePair_length, booleanList_encoding_length]
    omega
  have init : (enc b).length ≤ N := by
    simp only [N, encodePair_length]
    omega
  have width : b.1.length ≤ N := by rw [pair_length] at init; omega
  have fuel : pre.length ≤ N := by
    simp [N, encodePair_length, booleanList_encoding_length, parts]
    omega
  have h := fold_bounds pre b.1 b.2
  change (pre.foldl step b).1.length ≤ b.1.length ∧
    (enc (pre.foldl step b).2).length ≤ (enc b.2).length +
      pre.length * (2 * clauseBound.eval b.1.length + 1) at h
  have growth : (enc (pre.foldl step b)).length ≤ (enc b).length +
      pre.length * (2 * clauseBound.eval b.1.length + 1) := by
    rw [pair_length, pair_length]
    omega
  have compare := polynomial_eval_mono clauseBound width
  have product : pre.length * (2 * clauseBound.eval b.1.length + 1) ≤
      N * (2 * clauseBound.eval N + 1) := Nat.mul_le_mul fuel (by omega)
  change _ ≤ foldBound.eval N
  simp only [foldBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

@[fun_prop] private theorem fold_poly : Poly (fun x : RSGRecognition.Word × ParseState => x.1.foldl step x.2) :=
  ⟨step_poly.program.listFold false foldBound fold_size⟩

@[fun_prop] theorem parse_poly : Poly parse := by
  unfold parse
  have asInput : Poly (id : RSGRecognition.Word → RSGRecognition.Word) := Poly.identity
  have initial : Poly (fun _ : RSGRecognition.Word => ([] : Clauses)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := RSGRecognition.Word) (β := Clauses) []
  have run := fold_poly.comp (asInput.pair (asInput.pair initial))
  exact parser_reverse_poly.comp (Poly.snd.comp run)

@[fun_prop] private theorem renderLiteral_poly : Poly renderLiteral := by
  unfold renderLiteral
  fun_prop

@[fun_prop] private theorem renderClause_poly : Poly renderClause := by
  unfold renderClause
  fun_prop

@[fun_prop] private theorem renderFormula_poly : Poly renderFormula := by
  unfold renderFormula
  apply Poly.list_flatMap
  · exact renderClause_poly.comp Poly.snd
  · exact Poly.identity

private theorem wordEq (v : RSGRecognition.Word × RSGRecognition.Word) :
    (v.1 == v.2) = (decide (v.1.length = v.2.length) && (List.range v.1.length).all
      (fun i => v.1[i]?.getD false == v.2[i]?.getD false)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h, hh⟩
    apply List.ext_getElem h
    intro i h1 h2
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hh i h1

@[fun_prop] private theorem wordEq_poly : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word => v.1 == v.2) := by
  let left : (RSGRecognition.Word × RSGRecognition.Word) × ℕ → Bool :=
    fun x => x.1.1[x.2]?.getD false
  let right : (RSGRecognition.Word × RSGRecognition.Word) × ℕ → Bool :=
    fun x => x.1.2[x.2]?.getD false
  have leftTime : Poly left := Poly.list_getD_comp false (Poly.fst.comp Poly.fst) Poly.snd
  have rightTime : Poly right := Poly.list_getD_comp false (Poly.snd.comp Poly.fst) Poly.snd
  have tests := boolEq_poly.comp (leftTime.pair rightTime)
  have indices := Poly.list_indices.comp (Poly.fst : Poly (Prod.fst : RSGRecognition.Word × RSGRecognition.Word → _))
  have equalLength : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word => decide (v.1.length = v.2.length)) :=
    Poly.nat_eq_comp (Poly.list_length.comp Poly.fst) (Poly.list_length.comp Poly.snd)
  have test : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word =>
    decide (v.1.length = v.2.length) && (List.range v.1.length).all
      (fun i => v.1[i]?.getD false == v.2[i]?.getD false)) :=
    Poly.bool_and.comp (equalLength.pair (list_all_poly tests indices))
  exact ⟨test.program.congr _ (fun v => (wordEq v).symm)⟩

@[fun_prop] theorem canonical_poly : Poly canonical := by
  unfold canonical
  exact wordEq_poly.comp (Poly.pair (renderFormula_poly.comp parse_poly) Poly.identity)

end Runtime
end RSGPaper.VIGSATParser

/- From Work_VIGNumericVertices.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition RSGPaper.VIGClauseConstraints RSGPaper.VIGColoredGadget RSGPaper.VIGFormulaGadget
open RSGPaper.VIGSATParser OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem natDiv_poly : Poly (fun p : ℕ × ℕ => p.1 / p.2) :=
  ⟨PolyProgram.natDiv⟩

@[fun_prop] theorem natMod_poly : Poly (fun p : ℕ × ℕ => p.1 % p.2) :=
  ⟨PolyProgram.natMod⟩

@[fun_prop] theorem natDiv_comp_poly {A : Type} [Coding A] {f g : A → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) :=
  natDiv_poly.comp (hf.pair hg)

@[fun_prop] theorem natMod_comp_poly {A : Type} [Coding A] {f g : A → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) :=
  natMod_poly.comp (hf.pair hg)

/-- Enumerate a range whose polynomial size is supplied by the length of a list. -/
def repeatedIndices {A : Type} (k : ℕ) (xs : List A) : List ℕ :=
  List.range (xs.flatMap (fun _ => List.replicate k false)).length

theorem repeatedIndices_eq {A : Type} (k : ℕ) (xs : List A) :
    repeatedIndices k xs = List.range (k * xs.length) := by
  have length : (xs.flatMap (fun _ => List.replicate k false)).length = k * xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.mul_succ, Nat.add_comm]
  rw [repeatedIndices, length]

@[fun_prop] theorem repeatedIndices_poly {A : Type} [Coding A] [Inhabited A] (k : ℕ) :
    Poly (repeatedIndices (A := A) k) := by
  unfold repeatedIndices
  have repeated : Poly (fun _ : List A × A => List.replicate k false) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := List A × A) (β := List Bool) (List.replicate k false)
  exact Poly.list_indices.comp (Poly.list_flatMap repeated Poly.identity)

private def bitAt (code divisor : ℕ) : Bit := (code / divisor % 2 : ℕ)

theorem val_bitAt (code divisor : ℕ) : (bitAt code divisor).val = code / divisor % 2 :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))

def labelOfCode (code : ℕ) : RawLabel :=
  (![bitAt code 1, bitAt code 2, bitAt code 4, bitAt code 8], bitAt code 16)

@[simp] theorem labelOfCode_labelCode (a : RawLabel) : labelOfCode (labelCode a) = a := by
  have a0 := (a.1 0).val_lt
  have a1 := (a.1 1).val_lt
  have a2 := (a.1 2).val_lt
  have a3 := (a.1 3).val_lt
  have a4 := a.2.val_lt
  apply Prod.ext
  · funext i
    fin_cases i
    · apply ZMod.val_injective 2
      change (bitAt (labelCode a) 1).val = (a.1 0).val
      rw [val_bitAt, labelCode]
      omega
    · apply ZMod.val_injective 2
      change (bitAt (labelCode a) 2).val = (a.1 1).val
      rw [val_bitAt, labelCode]
      omega
    · apply ZMod.val_injective 2
      change (bitAt (labelCode a) 4).val = (a.1 2).val
      rw [val_bitAt, labelCode]
      omega
    · apply ZMod.val_injective 2
      change (bitAt (labelCode a) 8).val = (a.1 3).val
      rw [val_bitAt, labelCode]
      omega
  · apply ZMod.val_injective 2
    change (bitAt (labelCode a) 16).val = a.2.val
    rw [val_bitAt, labelCode]
    omega

abbrev PointData := ℕ × ℕ × ℕ × ℕ

def codeData (F : Formula) : Point (Block F) → PointData
  | .element j a => (blockCode F j, 0, labelCode a, 0)
  | .arcStart j a h => (blockCode F j, 1, labelCode a, labelCode h)
  | .arcEnd j a h => (blockCode F j, 2, labelCode a, labelCode h)
  | .port j i b => (blockCode F j, 3, i.val, b.val)

def pointNumber (F : Formula) : Point (Block F) → ℕ
  | .element j a => 2088 * blockCode F j + labelCode a
  | .arcStart j a h => 2088 * blockCode F j + (32 + 32 * labelCode a + labelCode h)
  | .arcEnd j a h => 2088 * blockCode F j + (1056 + 32 * labelCode a + labelCode h)
  | .port j i b => 2088 * blockCode F j + (2080 + 2 * i.val + b.val)

def pointData (n : ℕ) : PointData :=
  let j := n / 2088
  let k := n % 2088
  if k < 32 then (j, 0, k, 0)
  else if k < 1056 then (j, 1, (k - 32) / 32, (k - 32) % 32)
  else if k < 2080 then (j, 2, (k - 1056) / 32, (k - 1056) % 32)
  else (j, 3, (k - 2080) / 2, (k - 2080) % 2)

@[fun_prop] theorem pointData_poly : Poly pointData := by
  unfold pointData
  fun_prop

@[simp] theorem pointData_pointNumber (F : Formula) (p : Point (Block F)) :
    pointData (pointNumber F p) = codeData F p := by
  have parts (j r : ℕ) (h : r < 2088) :
      (2088 * j + r) / 2088 = j ∧ (2088 * j + r) % 2088 = r := by omega
  cases p with
  | element j a =>
    have aBound := labelCode_lt a
    obtain ⟨quot, rem⟩ := parts (blockCode F j) (labelCode a) (by omega)
    simp [pointData, pointNumber, codeData, quot, rem, aBound]
  | arcStart j a h =>
    have aBound := labelCode_lt a
    have hBound := labelCode_lt h
    let r := 32 + 32 * labelCode a + labelCode h
    obtain ⟨quot, rem⟩ := parts (blockCode F j) r (by dsimp [r]; omega)
    change pointData (2088 * blockCode F j + r) = (blockCode F j, 1, labelCode a, labelCode h)
    have low : ¬ r < 32 := by dsimp [r]; omega
    have high : r < 1056 := by dsimp [r]; omega
    have first : (r - 32) / 32 = labelCode a := by dsimp [r]; omega
    have second : (r - 32) % 32 = labelCode h := by dsimp [r]; omega
    simp [pointData, quot, rem, low, high, first, second]
  | arcEnd j a h =>
    have aBound := labelCode_lt a
    have hBound := labelCode_lt h
    let r := 1056 + 32 * labelCode a + labelCode h
    obtain ⟨quot, rem⟩ := parts (blockCode F j) r (by dsimp [r]; omega)
    change pointData (2088 * blockCode F j + r) = (blockCode F j, 2, labelCode a, labelCode h)
    have low : ¬ r < 32 := by dsimp [r]; omega
    have middle : ¬ r < 1056 := by dsimp [r]; omega
    have high : r < 2080 := by dsimp [r]; omega
    have first : (r - 1056) / 32 = labelCode a := by dsimp [r]; omega
    have second : (r - 1056) % 32 = labelCode h := by dsimp [r]; omega
    simp [pointData, quot, rem, low, middle, high, first, second]
  | port j i b =>
    have iBound := i.isLt
    have bBound := b.val_lt
    let r := 2080 + 2 * i.val + b.val
    obtain ⟨quot, rem⟩ := parts (blockCode F j) r (by dsimp [r]; omega)
    change pointData (2088 * blockCode F j + r) = (blockCode F j, 3, i.val, b.val)
    have low : ¬ r < 32 := by dsimp [r]; omega
    have middle : ¬ r < 1056 := by dsimp [r]; omega
    have high : ¬ r < 2080 := by dsimp [r]; omega
    have first : (r - 2080) / 2 = i.val := by dsimp [r]; omega
    have second : (r - 2080) % 2 = b.val := by dsimp [r]; omega
    simp [pointData, quot, rem, low, middle, high, first, second]

theorem pointNumber_lt (F : Formula) (p : Point (Block F)) :
    pointNumber F p < 4176 * F.length := by
  have block_bound (j : Block F) : blockCode F j < 2 * F.length := by
    have h := j.1.isLt
    have b := j.2.toNat_lt
    unfold blockCode
    omega
  cases p with
  | element j a =>
    have hb := block_bound j
    have ha := labelCode_lt a
    simp only [pointNumber]
    omega
  | arcStart j a h | arcEnd j a h =>
    have hb := block_bound j
    have ha := labelCode_lt a
    have hh := labelCode_lt h
    simp only [pointNumber]
    all_goals omega
  | port j i b =>
    have hb := block_bound j
    have hi := i.isLt
    have hv := b.val_lt
    simp only [pointNumber]
    omega

private theorem codeData_injective (F : Formula) : Function.Injective (codeData F) := by
  intro p q same
  have sameBlock := congrArg Prod.fst same
  have sameTag := congrArg (fun a : PointData => a.2.1) same
  have sameFirst := congrArg (fun a : PointData => a.2.2.1) same
  have sameSecond := congrArg (fun a : PointData => a.2.2.2) same
  cases p <;> cases q
  all_goals simp only [codeData, (blockCode_injective F).eq_iff] at sameBlock sameTag sameFirst sameSecond
  all_goals try omega
  all_goals subst_vars
  · exact congrArg (Point.element _) (labelCode_injective sameFirst)
  · exact congrArg₂ (Point.arcStart _) (labelCode_injective sameFirst) (labelCode_injective sameSecond)
  · exact congrArg₂ (Point.arcEnd _) (labelCode_injective sameFirst) (labelCode_injective sameSecond)
  · exact congrArg₂ (Point.port _) (Fin.ext sameFirst) (ZMod.val_injective 2 sameSecond)

theorem pointNumber_injective (F : Formula) : Function.Injective (pointNumber F) := by
  intro p q same
  apply codeData_injective F
  simpa only [pointData_pointNumber] using congrArg pointData same

noncomputable def pointEquiv (F : Formula) : Point (Block F) ≃ Fin (4176 * F.length) := by
  let encode (p : Point (Block F)) : Fin (4176 * F.length) := ⟨pointNumber F p, pointNumber_lt F p⟩
  apply Equiv.ofBijective encode
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun p q h => pointNumber_injective F (congrArg Fin.val h), ?_⟩
  rw [point_card]
  simp only [Block, ClauseIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

@[simp] theorem pointEquiv_val (F : Formula) (p : Point (Block F)) :
    (pointEquiv F p).val = pointNumber F p := rfl

def vertexNumbers (cs : Clauses) : List ℕ := repeatedIndices 4176 cs

theorem vertexNumbers_eq (cs : Clauses) : vertexNumbers cs = List.range (4176 * cs.length) :=
  repeatedIndices_eq _ _

@[fun_prop] theorem vertexNumbers_poly : Poly vertexNumbers := repeatedIndices_poly _

end RSGPaper.VIGNumericVertices

/- From Work_VIGNumericWires.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition RSGPaper.VIGClauseConstraints RSGPaper.VIGColoredGadget RSGPaper.VIGFormulaGadget
open RSGPaper.VIGSATParser OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Computability

def colorNumber (n : ℕ) : ℕ :=
  let p := pointData n
  69 * p.1 +
    (if p.2.1 = 0 then 0 else if p.2.1 = 1 then 1 + p.2.2.2
      else if p.2.1 = 2 then 33 + p.2.2.2 else 65 + p.2.2.1)

@[fun_prop] theorem colorNumber_poly : Poly colorNumber := by
  unfold colorNumber
  fun_prop

@[simp] theorem colorNumber_pointNumber (F : Formula) (p : Point (Block F)) :
    colorNumber (pointNumber F p) = vertexColor F p := by
  cases p <;> simp [colorNumber, codeData]

def clauseAt (cs : Clauses) (i : ℕ) : Triple := cs[i]?.getD default

@[fun_prop] theorem clauseAt_poly : Poly (fun x : Clauses × ℕ => clauseAt x.1 x.2) :=
  Poly.list_getD _

@[fun_prop] theorem clauseAt_comp_poly {A : Type} [Coding A] {f : A → Clauses} {g : A → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => clauseAt (f x) (g x)) :=
  clauseAt_poly.comp (hf.pair hg)

theorem clauseAt_toFormula (cs : Clauses) (i : ClauseIndex (toFormula cs)) :
    toClause (clauseAt cs i.val) = (toFormula cs)[i.val] := by
  have bound : i.val < cs.length := by simpa [toFormula] using i.isLt
  simp [clauseAt, List.getElem?_eq_getElem bound, toFormula]

def wireNumber (cs : Clauses) (n : ℕ) : ℕ × ℕ :=
  let i := n / 8
  let branch := decide (n / 4 % 2 = 1)
  let slot := n % 4
  let c := clauseAt cs i
  if decide (slot = 0) || (branch && decide (slot = 3)) then (0, 0)
  else if slot = 1 then (1, i)
  else if branch then (2, c.2.2.1)
  else if slot = 2 then (2, c.1.1) else (2, c.2.1.1)

@[fun_prop] theorem wireNumber_poly : Poly (fun x : Clauses × ℕ => wireNumber x.1 x.2) := by
  unfold wireNumber
  fun_prop

@[fun_prop] theorem wireNumber_comp_poly {A : Type} [Coding A] {f : A → Clauses} {g : A → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => wireNumber (f x) (g x)) :=
  wireNumber_poly.comp (hf.pair hg)

private def sharedBitCode {F : Formula} : SharedBit (ClauseIndex F) → ℕ × ℕ
  | .marker => (0, 0)
  | .auxiliary i => (1, i.val)
  | .inputBit n => (2, n)

private theorem sharedBitCode_injective (F : Formula) : Function.Injective (sharedBitCode (F := F)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [sharedBitCode, Fin.ext_iff]

private theorem rank_parts (i j k : ℕ) (hj : j < 2) (hk : k < 4) :
    (8 * i + 4 * j + k) / 8 = i ∧ (8 * i + 4 * j + k) / 4 % 2 = j ∧
      (8 * i + 4 * j + k) % 4 = k := by omega

@[simp] private theorem wireNumber_rank (cs : Clauses) (a : Occurrence (Block (toFormula cs))) :
    wireNumber cs (occurrenceRank _ a) = sharedBitCode (wire _ a) := by
  rcases a with ⟨⟨i, b⟩, slot⟩
  have parts : occurrenceRank (toFormula cs) ((i, b), slot) / 8 = i.val ∧
      occurrenceRank (toFormula cs) ((i, b), slot) / 4 % 2 = b.toNat ∧
      occurrenceRank (toFormula cs) ((i, b), slot) % 4 = slot.val :=
    rank_parts i.val b.toNat slot.val b.toNat_lt slot.isLt
  have atClause := clauseAt_toFormula cs i
  unfold wireNumber
  simp only [parts.1, parts.2.1, parts.2.2]
  cases b <;> fin_cases slot <;>
    simp [wire, ← atClause, toClause, sharedBitCode]

theorem rank_lt (F : Formula) (a : Occurrence (Block F)) : occurrenceRank F a < 8 * F.length := by
  have h := a.1.1.isLt
  have hb := a.1.2.toNat_lt
  have hs := a.2.isLt
  unfold occurrenceRank
  omega

theorem exists_rank (F : Formula) (n : ℕ) (hn : n < 8 * F.length) :
    ∃ a : Occurrence (Block F), occurrenceRank F a = n := by
  let i : ClauseIndex F := ⟨n / 8, by omega⟩
  let j : Bool := decide (n / 4 % 2 = 1)
  let k : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨((i, j), k), ?_⟩
  have digit : j.toNat = n / 4 % 2 := by
    by_cases branch : n / 4 % 2 = 1
    · simp [j, branch]
    · have zero : n / 4 % 2 = 0 := by omega
      simp [j, zero]
  change 8 * (n / 8) + 4 * j.toNat + n % 4 = n
  rw [digit]
  omega

def sameWire (cs : Clauses) (a b : ℕ) : Bool :=
  let x := wireNumber cs a
  let y := wireNumber cs b
  decide (x.1 = y.1) && decide (x.2 = y.2)

@[fun_prop] theorem sameWire_poly : Poly (fun x : Clauses × ℕ × ℕ => sameWire x.1 x.2.1 x.2.2) := by
  unfold sameWire
  fun_prop

@[fun_prop] theorem sameWire_comp_poly {A : Type} [Coding A] {f : A → Clauses} {g h : A → ℕ}
    (hf : Poly f) (hg : Poly g) (hh : Poly h) : Poly (fun a => sameWire (f a) (g a) (h a)) :=
  sameWire_poly.comp (hf.pair (hg.pair hh))

@[simp] private theorem sameWire_rank (cs : Clauses) (a b : Occurrence (Block (toFormula cs))) :
    sameWire cs (occurrenceRank _ a) (occurrenceRank _ b) = true ↔ wire _ a = wire _ b := by
  simp only [sameWire, wireNumber_rank, Bool.and_eq_true, decide_eq_true_eq,
    ← Prod.ext_iff, (sharedBitCode_injective (toFormula cs)).eq_iff]

def syncNumber (cs : Clauses) (a b : ℕ) : Bool :=
  sameWire cs a b && decide (a < b) && (repeatedIndices 8 cs).all (fun c =>
    !(sameWire cs c a && decide (a < c) && decide (c < b)))

private abbrev WireTestInput := Clauses × ℕ × ℕ

@[fun_prop] theorem syncNumber_poly : Poly (fun x : Clauses × ℕ × ℕ => syncNumber x.1 x.2.1 x.2.2) := by
  have endpoints : Poly (fun p : WireTestInput => sameWire p.1 p.2.1 p.2.2 && decide (p.2.1 < p.2.2)) := by
    fun_prop
  have checks : Poly (fun p : WireTestInput × ℕ =>
      !(sameWire p.1.1 p.2 p.1.2.1 && decide (p.1.2.1 < p.2) && decide (p.2 < p.1.2.2))) := by
    fun_prop
  have candidates : Poly (fun p : WireTestInput => repeatedIndices 8 p.1) := (repeatedIndices_poly 8).comp Poly.fst
  exact Poly.bool_and.comp (endpoints.pair (list_all_poly checks candidates))

@[fun_prop] theorem syncNumber_comp_poly {A : Type} [Coding A] {f : A → Clauses} {g h : A → ℕ}
    (hf : Poly f) (hg : Poly g) (hh : Poly h) : Poly (fun a => syncNumber (f a) (g a) (h a)) :=
  syncNumber_poly.comp (hf.pair (hg.pair hh))

@[simp] theorem syncNumber_ranks (cs : Clauses) (a b : Occurrence (Block (toFormula cs))) :
    syncNumber cs (occurrenceRank _ a) (occurrenceRank _ b) = true ↔ wiring (toFormula cs) a b := by
  rw [syncNumber, repeatedIndices_eq]
  have count : (toFormula cs).length = cs.length := by simp [toFormula]
  have empty : ((List.range (8 * cs.length)).all (fun c =>
      !(sameWire cs c (occurrenceRank _ a) && decide (occurrenceRank _ a < c) &&
        decide (c < occurrenceRank _ b)))) = true ↔
      ¬ ∃ c, wire _ c = wire _ a ∧ occurrenceRank _ a < occurrenceRank _ c ∧
        occurrenceRank _ c < occurrenceRank _ b := by
    rw [List.all_eq_true]
    constructor
    · intro noBetween
      rintro ⟨c, wireEq, after, before⟩
      have bound := rank_lt _ c
      rw [count] at bound
      have excluded := noBetween _ (List.mem_range.mpr bound)
      simp [(sameWire_rank cs c a).mpr wireEq, after, before] at excluded
    · intro noBetween n inRange
      have bound := List.mem_range.mp inRange
      rw [← count] at bound
      obtain ⟨c, rfl⟩ := exists_rank (toFormula cs) n bound
      rw [Bool.not_eq_true_eq_eq_false]
      apply Bool.eq_false_of_not_eq_true
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq, sameWire_rank] at h
      exact noBetween ⟨c, h.1.1, h.1.2, h.2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, sameWire_rank, empty, follows]
  tauto

end RSGPaper.VIGNumericVertices

/- From Work_VIGNumericAdjacency.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition RSGPaper.VIGClauseConstraints RSGPaper.VIGColoredGadget RSGPaper.VIGFormulaGadget
open RSGPaper.VIGSATParser OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Computability

abbrev FormSigns := Bool × Bool × Bool × Bool

def formOfSigns (x : FormSigns) : LocalForm :=
  if x.1 then secondForm x.2.2.2 else firstForm x.2.1 x.2.2.1

def formSigns (cs : Clauses) (j : ℕ) : FormSigns :=
  let c := clauseAt cs (j / 2)
  (decide (j % 2 = 1), c.1.2, c.2.1.2, c.2.2.2)

@[fun_prop] theorem formSigns_poly : Poly (fun x : Clauses × ℕ => formSigns x.1 x.2) := by
  unfold formSigns
  fun_prop

@[fun_prop] theorem formSigns_comp_poly {A : Type} [Coding A] {f : A → Clauses} {g : A → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => formSigns (f x) (g x)) :=
  formSigns_poly.comp (hf.pair hg)

@[simp] theorem formOfSigns_of_block (cs : Clauses) (j : Block (toFormula cs)) :
    formOfSigns (formSigns cs (blockCode _ j)) = forms (toFormula cs) j := by
  rcases j with ⟨i, b⟩
  have bound := b.toNat_lt
  have q : blockCode (toFormula cs) (i, b) / 2 = i.val := by
    change (2 * i.val + b.toNat) / 2 = i.val
    omega
  have r : blockCode (toFormula cs) (i, b) % 2 = b.toNat := by
    change (2 * i.val + b.toNat) % 2 = b.toNat
    omega
  have eqClause := clauseAt_toFormula cs i
  unfold formSigns
  simp only [q, r]
  cases b <;> simp [formOfSigns, forms, ← eqClause, toClause]

/-- A fixed-size table for each possible local form. Its input contains only four bits. -/
@[irreducible] def multiplicationTable (s : FormSigns) : List (List ℕ) :=
  (List.range 32).map fun a => (List.range 32).map fun h =>
    labelCode (rawMul (formOfSigns s) (labelOfCode a) (labelOfCode h))

theorem multiplicationTable_poly : Poly multiplicationTable := by
  refine ⟨PolyProgram.boolFunction _ _ _ ?_⟩
  exact encodePair_injective encodeBool_injective
    (encodePair_injective encodeBool_injective (encodePair_injective encodeBool_injective encodeBool_injective))

@[irreducible] def productCode (cs : Clauses) (j a h : ℕ) : ℕ :=
  ((multiplicationTable (formSigns cs j))[a]?.getD [])[h]?.getD 0

private abbrev ProductInput := Clauses × ℕ × ℕ × ℕ

theorem productCode_poly : Poly (fun x : Clauses × ℕ × ℕ × ℕ => productCode x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold productCode
  have block : Poly (fun x : ProductInput => formSigns x.1 x.2.1) := by fun_prop
  have a : Poly (fun x : ProductInput => x.2.2.1) := by fun_prop
  have h : Poly (fun x : ProductInput => x.2.2.2) := by fun_prop
  have table := multiplicationTable_poly.comp block
  have row := Poly.list_getD_comp ([] : List ℕ) table a
  exact Poly.list_getD_comp 0 row h

theorem productCode_comp_poly {A : Type} [Coding A] {f : A → Clauses} {g h i : A → ℕ}
    (hf : Poly f) (hg : Poly g) (hh : Poly h) (hi : Poly i) :
    Poly (fun x => productCode (f x) (g x) (h x) (i x)) :=
  productCode_poly.comp (hf.pair (hg.pair (hh.pair hi)))

@[simp] theorem productCode_labels (cs : Clauses) (j : Block (toFormula cs)) (a h : RawLabel) :
    productCode cs (blockCode _ j) (labelCode a) (labelCode h) =
      labelCode (rawMul (forms (toFormula cs) j) a h) := by
  have indexA := labelCode_lt a
  have indexH := labelCode_lt h
  have first : labelCode a < (multiplicationTable (formSigns cs (blockCode _ j))).length := by
    simpa [multiplicationTable] using indexA
  unfold productCode
  rw [List.getElem?_eq_getElem first]
  simp only [Option.getD_some, multiplicationTable, List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem (by simpa using indexH)]
  simp

def labelBitNumber (c slot : ℕ) : ℕ :=
  c / (if slot = 0 then 1 else if slot = 1 then 2 else if slot = 2 then 4 else 8) % 2

@[fun_prop] theorem labelBitNumber_poly : Poly (fun x : ℕ × ℕ => labelBitNumber x.1 x.2) := by
  unfold labelBitNumber
  fun_prop

@[fun_prop] theorem labelBitNumber_comp_poly {A : Type} [Coding A] {f g : A → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => labelBitNumber (f x) (g x)) :=
  labelBitNumber_poly.comp (hf.pair hg)

@[simp] theorem labelBitNumber_labelCode (a : RawLabel) (i : Fin 4) :
    labelBitNumber (labelCode a) i.val = (a.1 i).val := by
  have h := congrArg (fun b : RawLabel => (b.1 i).val) (labelOfCode_labelCode a)
  fin_cases i <;> simpa [labelBitNumber, labelOfCode, VIGNumericVertices.val_bitAt] using h

def directedEdge (cs : Clauses) (x y : PointData) : Bool :=
  let j := x.1
  let k := y.1
  let s := x.2.1
  let t := y.2.1
  let a := x.2.2.1
  let b := y.2.2.1
  let h := x.2.2.2
  let q := y.2.2.2
  if decide (s = 3) && decide (t = 3) then syncNumber cs (4 * j + a) (4 * k + b) && decide (h = q)
  else if decide (j = k) then
    if decide (s = 0) && decide (t = 1) then decide (a = b)
    else if decide (s = 1) && decide (t = 2) then decide (a = b) && decide (h = q)
    else if decide (s = 2) && decide (t = 0) then decide (productCode cs j a h = b)
    else if decide (s = 0) && decide (t = 3) then decide (labelBitNumber a b = q)
    else false
  else false

private abbrev AdjacencyInput := Clauses × PointData × PointData

@[fun_prop] theorem directedEdge_poly : Poly (fun x : Clauses × PointData × PointData => directedEdge x.1 x.2.1 x.2.2) := by
  have tags (s t : ℕ) : Poly (fun x : AdjacencyInput => decide (x.2.1.2.1 = s) && decide (x.2.2.2.1 = t)) := by fun_prop
  have sameBlock : Poly (fun x : AdjacencyInput => decide (x.2.1.1 = x.2.2.1)) := by fun_prop
  have sameSource : Poly (fun x : AdjacencyInput => decide (x.2.1.2.2.1 = x.2.2.2.2.1)) := by fun_prop
  have sameGenerator : Poly (fun x : AdjacencyInput => decide (x.2.1.2.2.2 = x.2.2.2.2.2)) := by fun_prop
  have middle := Poly.bool_and.comp (sameSource.pair sameGenerator)
  have portEdges : Poly (fun x : AdjacencyInput =>
      syncNumber x.1 (4 * x.2.1.1 + x.2.1.2.2.1) (4 * x.2.2.1 + x.2.2.2.2.1) &&
        decide (x.2.1.2.2.2 = x.2.2.2.2.2)) := by fun_prop
  have productTime : Poly (fun x : AdjacencyInput =>
      productCode x.1 x.2.1.1 x.2.1.2.2.1 x.2.1.2.2.2) :=
    productCode_comp_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have endpoint : Poly (fun x : AdjacencyInput => x.2.2.2.2.1) := by fun_prop
  have arrow := Poly.nat_eq_comp productTime endpoint
  have elementPort : Poly (fun x : AdjacencyInput =>
      decide (labelBitNumber x.2.1.2.2.1 x.2.2.2.2.1 = x.2.2.2.2.2)) := by fun_prop
  have none : Poly (fun _ : AdjacencyInput => false) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := AdjacencyInput) (β := Bool) false
  exact Poly.ite (tags 3 3) portEdges
    (Poly.ite sameBlock (Poly.ite (tags 0 1) sameSource
      (Poly.ite (tags 1 2) middle (Poly.ite (tags 2 0) arrow (Poly.ite (tags 0 3) elementPort none)))) none)

def coloredAdjacent (cs : Clauses) (x y : ℕ) : Bool :=
  directedEdge cs (pointData x) (pointData y) || directedEdge cs (pointData y) (pointData x)

@[fun_prop] theorem coloredAdjacent_poly : Poly (fun x : Clauses × ℕ × ℕ => coloredAdjacent x.1 x.2.1 x.2.2) := by
  have p : Poly (fun x : Clauses × ℕ × ℕ => (x.1, pointData x.2.1, pointData x.2.2)) := by fun_prop
  have q : Poly (fun x : Clauses × ℕ × ℕ => (x.1, pointData x.2.2, pointData x.2.1)) := by fun_prop
  exact Poly.bool_or.comp ((directedEdge_poly.comp p).pair (directedEdge_poly.comp q))

@[fun_prop] theorem coloredAdjacent_comp_poly {A : Type} [Coding A] {f : A → Clauses} {g h : A → ℕ}
    (hf : Poly f) (hg : Poly g) (hh : Poly h) : Poly (fun x => coloredAdjacent (f x) (g x) (h x)) :=
  coloredAdjacent_poly.comp (hf.pair (hg.pair hh))

theorem rank_block_slot (F : Formula) (j : Block F) (slot : Fin 4) :
    4 * blockCode F j + slot.val = occurrenceRank F (j, slot) := by
  simp only [blockCode, occurrenceRank]
  omega

theorem coloredAdjacent_correct (cs : Clauses) (p q : Point (Block (toFormula cs))) :
    coloredAdjacent cs (pointNumber _ p) (pointNumber _ q) = true ↔ (coloredGraph (toFormula cs)).Adj p q := by
  rw [coloredAdjacent, pointData_pointNumber, pointData_pointNumber]
  change _ ↔ gadgetAdj (forms (toFormula cs)) (wiring (toFormula cs)) p q
  cases p <;> cases q <;>
    simp [directedEdge, codeData, gadgetAdj, SyncRelated, rank_block_slot,
      (blockCode_injective (toFormula cs)).eq_iff, labelCode_injective.eq_iff,
      (ZMod.val_injective 2).eq_iff]
  tauto

end RSGPaper.VIGNumericVertices

/- From Work_VIGNumericTails.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition RSGPaper.VIGClauseConstraints RSGPaper.VIGColoredGadget RSGPaper.VIGFormulaGadget
open RSGPaper.VIGSATParser OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[simp] theorem mem_productList {A B : Type} {as : List A} {bs : List B} {a : A} {b : B} :
    (a, b) ∈ List.product as bs ↔ a ∈ as ∧ b ∈ bs :=
  List.mem_product

@[fun_prop] theorem productList_poly {A B C : Type} [Coding A] [Coding B] [Coding C] [Inhabited A]
    [Inhabited B] {as : C → List A} {bs : C → List B} (ha : Poly as) (hb : Poly bs) :
    Poly (fun x => List.product (as x) (bs x)) := by
  unfold List.product
  apply Poly.list_flatMap _ ha
  exact Poly.list_map (by fun_prop) (hb.comp Poly.fst)

abbrev TailData := ℕ × ℕ × ℕ
abbrev UncoloredData := ℕ × ℕ × ℕ × ℕ

def oldData (p : ℕ) : UncoloredData := (0, p, 0, 0)
def tailData (t : TailData) : UncoloredData := (1, t)

@[fun_prop] theorem oldData_poly : Poly oldData := by unfold oldData; fun_prop
@[fun_prop] theorem tailData_poly : Poly tailData := by unfold tailData; fun_prop

def armSize (p arm : ℕ) : ℕ := if arm = 0 then 1 else if arm = 1 then 2 else colorNumber p + 3

@[fun_prop] theorem armSize_poly : Poly (fun x : ℕ × ℕ => armSize x.1 x.2) := by
  unfold armSize
  fun_prop

@[fun_prop] theorem armSize_comp_poly {A : Type} [Coding A] {f g : A → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => armSize (f x) (g x)) := armSize_poly.comp (hf.pair hg)

@[simp] theorem armSize_pointNumber (F : Formula) (p : Point (Block F)) (i : Fin 3) :
    armSize (pointNumber F p) i.val = VIGColorRemoval.armLength (vertexColor F p) i := by
  unfold armSize VIGColorRemoval.armLength
  simp only [colorNumber_pointNumber, Fin.ext_iff, Fin.val_zero, Fin.val_one]

def offsetBudget (cs : Clauses) : List ℕ := repeatedIndices 138 (default :: cs)

@[fun_prop] theorem offsetBudget_poly : Poly offsetBudget := by
  unfold offsetBudget
  fun_prop

def tailCandidates (cs : Clauses) : List TailData :=
  List.product (vertexNumbers cs) (List.product [0, 1, 2] (offsetBudget cs))

@[fun_prop] theorem tailCandidates_poly : Poly tailCandidates := by
  unfold tailCandidates
  fun_prop

def validTail (t : TailData) : Bool := decide (t.2.2 < armSize t.1 t.2.1)

@[fun_prop] theorem validTail_poly : Poly validTail := by unfold validTail; fun_prop

def uncoloredVertices (cs : Clauses) : List UncoloredData :=
  (vertexNumbers cs).map oldData ++ ((tailCandidates cs).filter validTail).map tailData

@[fun_prop] theorem uncoloredVertices_poly : Poly uncoloredVertices := by
  unfold uncoloredVertices
  fun_prop

theorem uncoloredVertices_nodup (cs : Clauses) : (uncoloredVertices cs).Nodup := by
  have old : (vertexNumbers cs).Nodup := by simp [vertexNumbers_eq, List.nodup_range]
  have arms : ([0, 1, 2] : List ℕ).Nodup := by decide
  have offsets : (offsetBudget cs).Nodup := by simp [offsetBudget, repeatedIndices_eq, List.nodup_range]
  have tails : (tailCandidates cs).Nodup := old.product (arms.product offsets)
  refine (old.map (?_ : Function.Injective oldData)).append
    ((tails.filter _).map (?_ : Function.Injective tailData)) ?_
  · intro a b same
    exact congrArg (fun p : UncoloredData => p.2.1) same
  · intro a b same
    exact congrArg Prod.snd same
  · rintro p hp hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q, _, same⟩ := List.mem_map.mp hq
    exact Nat.one_ne_zero (congrArg Prod.fst same)

def codeUncolored (F : Formula) : VIGColorRemoval.Vertex (vertexColor F) → UncoloredData
  | .inl p => oldData (pointNumber F p)
  | .inr ⟨p, i, k⟩ => tailData (pointNumber F p, i.val, k.val)

theorem codeUncolored_injective (F : Formula) : Function.Injective (codeUncolored F) := by
  rintro (p | ⟨p, i, a⟩) (q | ⟨q, j, b⟩) same
  · exact congrArg Sum.inl (pointNumber_injective F (congrArg (fun x : UncoloredData => x.2.1) same))
  · exact (Nat.zero_ne_one (congrArg Prod.fst same)).elim
  · exact (Nat.one_ne_zero (congrArg Prod.fst same)).elim
  · have points : p = q := pointNumber_injective F (congrArg (fun x : UncoloredData => x.2.1) same)
    have arms : i = j := Fin.ext (congrArg (fun x : UncoloredData => x.2.2.1) same)
    subst q
    subst j
    have offsets : a = b := Fin.ext (congrArg (fun x : UncoloredData => x.2.2.2) same)
    subst b
    rfl

private theorem mem_vertexNumbers (cs : Clauses) (n : ℕ) :
    n ∈ vertexNumbers cs ↔ ∃ p : Point (Block (toFormula cs)), pointNumber _ p = n := by
  have count : (toFormula cs).length = cs.length := by simp [toFormula]
  rw [vertexNumbers_eq, List.mem_range, ← count]
  constructor
  · intro bound
    let i : Fin (4176 * (toFormula cs).length) := ⟨n, bound⟩
    refine ⟨(pointEquiv (toFormula cs)).symm i, ?_⟩
    have h := (pointEquiv (toFormula cs)).apply_symm_apply i
    exact Fin.val_eq_of_eq h
  · rintro ⟨p, rfl⟩
    exact pointNumber_lt _ p

private theorem arm_bound (F : Formula) (p : Point (Block F)) (i : Fin 3) :
    armSize (pointNumber F p) i.val ≤ 138 * (F.length + 1) := by
  have block_bound (j : Block F) : blockCode F j < 2 * F.length := by
    have hi := j.1.isLt
    have hb := j.2.toNat_lt
    unfold blockCode
    omega
  have colorBound : vertexColor F p < 138 * F.length := by
    cases p with
    | element j a =>
      have h := block_bound j
      rw [vertexColor_element]
      omega
    | arcStart j a h =>
      have bound := block_bound j
      have size := labelCode_lt h
      rw [vertexColor_arcStart]
      omega
    | arcEnd j a h =>
      have bound := block_bound j
      have size := labelCode_lt h
      rw [vertexColor_arcEnd]
      omega
    | port j s b =>
      have bound := block_bound j
      have size := s.isLt
      rw [vertexColor_port]
      omega
  unfold armSize
  rw [colorNumber_pointNumber]
  split_ifs <;> omega

theorem mem_uncoloredVertices (cs : Clauses) (n : UncoloredData) :
    n ∈ uncoloredVertices cs ↔ ∃ v : VIGColorRemoval.Vertex (vertexColor (toFormula cs)),
      codeUncolored (toFormula cs) v = n := by
  have count : (toFormula cs).length = cs.length := by simp [toFormula]
  constructor
  · unfold uncoloredVertices
    rw [List.mem_append]
    rintro (old | tail)
    · obtain ⟨j, member, rfl⟩ := List.mem_map.mp old
      obtain ⟨p, rfl⟩ := (mem_vertexNumbers cs j).mp member
      exact ⟨.inl p, rfl⟩
    · obtain ⟨⟨j, arm, k⟩, member, rfl⟩ := List.mem_map.mp tail
      obtain ⟨candidate, valid⟩ := List.mem_filter.mp member
      simp only [tailCandidates, mem_productList] at candidate
      obtain ⟨p, rfl⟩ := (mem_vertexNumbers cs j).mp candidate.1
      have armBound : arm < 3 := by
        have h := candidate.2.1
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        omega
      let i : Fin 3 := ⟨arm, armBound⟩
      have size : k < VIGColorRemoval.armLength (vertexColor (toFormula cs) p) i := by
        rw [← armSize_pointNumber]
        exact of_decide_eq_true valid
      exact ⟨.inr ⟨p, i, ⟨k, size⟩⟩, rfl⟩
  · rintro ⟨p | ⟨p, i, k⟩, rfl⟩
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨_, (mem_vertexNumbers cs _).mpr ⟨p, rfl⟩, rfl⟩
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨(pointNumber _ p, i.val, k.val), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · simp only [tailCandidates, mem_productList, offsetBudget, repeatedIndices_eq, List.mem_range]
        refine ⟨(mem_vertexNumbers cs _).mpr ⟨p, rfl⟩, ?_, ?_⟩
        · have bound := i.isLt
          simp only [List.mem_cons, List.mem_nil_iff, or_false]
          omega
        · have bound := arm_bound (toFormula cs) p i
          rw [count] at bound
          rw [armSize_pointNumber] at bound
          exact k.isLt.trans_le bound
      · simp [validTail, k.isLt]

noncomputable def uncoloredEquiv (cs : Clauses) :
    Fin (uncoloredVertices cs).length ≃ VIGColorRemoval.Vertex (vertexColor (toFormula cs)) :=
  VIGGraphWord.enumerationOfCodes _ (uncoloredVertices_nodup cs) _
    (codeUncolored_injective (toFormula cs)) (mem_uncoloredVertices cs)

@[simp] theorem uncoloredEquiv_get (cs : Clauses) (i : Fin (uncoloredVertices cs).length) :
    codeUncolored _ (uncoloredEquiv cs i) = (uncoloredVertices cs).get i :=
  VIGGraphWord.enumerationOfCodes_get _ _ _ _ _ _

def uncoloredAdjacent (cs : Clauses) (x y : UncoloredData) : Bool :=
  if x.1 = 0 then
    if y.1 = 0 then coloredAdjacent cs x.2.1 y.2.1
    else decide (x.2.1 = y.2.1) && decide (y.2.2.2 = 0)
  else if y.1 = 0 then decide (y.2.1 = x.2.1) && decide (x.2.2.2 = 0)
  else decide (x.2.1 = y.2.1) && decide (x.2.2.1 = y.2.2.1) &&
    (decide (x.2.2.2 + 1 = y.2.2.2) || decide (y.2.2.2 + 1 = x.2.2.2))

@[fun_prop] theorem uncoloredAdjacent_poly :
    Poly (fun x : Clauses × UncoloredData × UncoloredData => uncoloredAdjacent x.1 x.2.1 x.2.2) := by
  unfold uncoloredAdjacent
  fun_prop

@[fun_prop] theorem uncoloredAdjacent_comp_poly {A : Type} [Coding A] {f : A → Clauses}
    {g h : A → UncoloredData} (hf : Poly f) (hg : Poly g) (hh : Poly h) :
    Poly (fun x => uncoloredAdjacent (f x) (g x) (h x)) := uncoloredAdjacent_poly.comp (hf.pair (hg.pair hh))

theorem uncoloredAdjacent_correct (cs : Clauses) (p q : VIGColorRemoval.Vertex (vertexColor (toFormula cs))) :
    uncoloredAdjacent cs (codeUncolored _ p) (codeUncolored _ q) = true ↔ (uncoloredGraph (toFormula cs)).Adj p q := by
  rcases p with p | ⟨p, i, a⟩ <;> rcases q with q | ⟨q, j, b⟩
  · exact coloredAdjacent_correct cs p q
  · change (decide (pointNumber _ p = pointNumber _ q) && decide (b.val = 0)) = true ↔ p = q ∧ b.val = 0
    simp only [Bool.and_eq_true, decide_eq_true_eq, (pointNumber_injective (toFormula cs)).eq_iff]
  · change (decide (pointNumber _ q = pointNumber _ p) && decide (a.val = 0)) = true ↔ q = p ∧ a.val = 0
    simp only [Bool.and_eq_true, decide_eq_true_eq, (pointNumber_injective (toFormula cs)).eq_iff]
  · change (decide (pointNumber _ p = pointNumber _ q) && decide (i.val = j.val) &&
      (decide (a.val + 1 = b.val) || decide (b.val + 1 = a.val))) = true ↔
        (p, i) = (q, j) ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      (pointNumber_injective (toFormula cs)).eq_iff, Fin.ext_iff, Prod.mk.injEq]

end RSGPaper.VIGNumericVertices

/- From Work_VIGIndexedSubdivision.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGIndexedSubdivision

open RSGRecognition OAI.MetricKMedian.Binary.Automatic RSGPaper.VIGNumericVertices

abbrev SubData := ℕ × ℕ × ℕ

def oldIndex (i : ℕ) : SubData := (0, i, 0)
def edgeIndex (p : ℕ × ℕ) : SubData := (1, p)

@[fun_prop] theorem oldIndex_poly : Poly oldIndex := by unfold oldIndex; fun_prop
@[fun_prop] theorem edgeIndex_poly : Poly edgeIndex := by unfold edgeIndex; fun_prop

def indexedEdges {A : Type} [Inhabited A] (L : List A) (adj : A → A → Bool) : List (ℕ × ℕ) :=
  let nums := List.range L.length
  (List.product nums nums).filter (fun p =>
    decide (p.1 < p.2) && adj (L[p.1]?.getD default) (L[p.2]?.getD default))

def subdivisionVertices {A : Type} [Inhabited A] (L : List A) (adj : A → A → Bool) : List SubData :=
  (List.range L.length).map oldIndex ++ (indexedEdges L adj).map edgeIndex

@[fun_prop] theorem indexedEdges_poly {C A : Type} [Coding C] [Coding A] [Inhabited C] [Inhabited A]
    {L : C → List A} {adj : C → A → A → Bool}
    (ls : Poly L) (test : Poly (fun p : C × A × A => adj p.1 p.2.1 p.2.2)) :
    Poly (fun x => indexedEdges (L x) (adj x)) := by
  have lists : Poly (fun p : C × ℕ × ℕ => L p.1) := ls.comp Poly.fst
  have ⟨left, right⟩ : (Poly (fun p : C × ℕ × ℕ => p.2.1)) ∧ (Poly (fun p : C × ℕ × ℕ => p.2.2)) :=
    ⟨Poly.fst.comp Poly.snd, Poly.snd.comp Poly.snd⟩
  have adjTime := test.comp (Poly.fst.pair ((Poly.list_getD_comp default lists left).pair
    (Poly.list_getD_comp default lists right)))
  have both := Poly.bool_and.comp ((Poly.nat_lt_comp left right).pair adjTime)
  have indices := Poly.list_indices.comp ls
  exact Poly.list_filter both (productList_poly indices indices)

@[fun_prop] theorem subdivisionVertices_poly {C A : Type} [Coding C] [Coding A] [Inhabited C] [Inhabited A]
    {L : C → List A} {adj : C → A → A → Bool}
    (ls : Poly L) (test : Poly (fun p : C × A × A => adj p.1 p.2.1 p.2.2)) :
    Poly (fun x => subdivisionVertices (L x) (adj x)) := by
  have oldTime := Poly.list_map (f := fun (_ : C) i => oldIndex i)
    (oldIndex_poly.comp (Poly.snd : Poly (Prod.snd : C × ℕ → ℕ)))
    (Poly.list_indices.comp ls)
  have edgeTime := Poly.list_map (f := fun (_ : C) p => edgeIndex p)
    (edgeIndex_poly.comp (Poly.snd : Poly (Prod.snd : C × (ℕ × ℕ) → ℕ × ℕ)))
    (indexedEdges_poly ls test)
  exact Poly.list_append.comp (oldTime.pair edgeTime)

theorem subdivisionVertices_nodup {A : Type} [Inhabited A] (L : List A) (adj : A → A → Bool) :
    (subdivisionVertices L adj).Nodup := by
  have indices : (List.range L.length).Nodup := List.nodup_range
  have edges : (indexedEdges L adj).Nodup := (indices.product indices).filter _
  refine (indices.map (?_ : Function.Injective oldIndex)).append
    (edges.map (?_ : Function.Injective edgeIndex)) ?_
  · intro i j same
    exact congrArg (fun x : SubData => x.2.1) same
  · intro i j same
    exact congrArg Prod.snd same
  · intro x fixed subdivided
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp fixed
    obtain ⟨_, _, same⟩ := List.mem_map.mp subdivided
    exact Nat.one_ne_zero (congrArg Prod.fst same)

section Semantics

variable {A V : Type} [Inhabited A] {L : List A} (e : Fin L.length ≃ V) (G : SimpleGraph V)

private abbrev sorted (a : Sym2 V) : Sym2 (Fin L.length) := a.map e.symm

private theorem sorted_repr (a : Sym2 V) : a = s(e (sorted e a).inf, e (sorted e a).sup) := by
  have repr : s((sorted e a).inf, (sorted e a).sup) = sorted e a :=
    (Sym2.sortEquiv (α := Fin L.length)).left_inv (sorted e a)
  have lifted := congrArg (Sym2.map e) repr
  simpa [sorted, Sym2.map_map, Function.comp_def] using lifted.symm

private theorem sorted_mk {i j : Fin L.length} (order : i ≤ j) :
    (sorted e s(e i, e j)).inf = i ∧ (sorted e s(e i, e j)).sup = j := by
  rw [show sorted e s(e i, e j) = s(i, j) by simp [sorted]]
  exact ⟨inf_eq_left.mpr order, sup_eq_right.mpr order⟩

def codeSub : Index G → SubData
  | .inl v => oldIndex (e.symm v).val
  | .inr a => edgeIndex ((sorted e a.val).inf.val, (sorted e a.val).sup.val)

theorem codeSub_injective : Function.Injective (codeSub e G) := by
  rintro (x | a) (y | b) same
  · exact congrArg Sum.inl (e.symm.injective (Fin.ext (congrArg (fun p : SubData => p.2.1) same)))
  · exact (Nat.zero_ne_one (congrArg Prod.fst same)).elim
  · exact (Nat.one_ne_zero (congrArg Prod.fst same)).elim
  · have left : (sorted e a.val).inf = (sorted e b.val).inf :=
      Fin.ext (congrArg (fun p : SubData => p.2.1) same)
    have right : (sorted e a.val).sup = (sorted e b.val).sup :=
      Fin.ext (congrArg (fun p : SubData => p.2.2) same)
    apply congrArg Sum.inr
    apply Subtype.ext
    rw [sorted_repr e a.val, sorted_repr e b.val, left, right]

theorem mem_subdivisionVertices (adj : A → A → Bool)
    (correct : ∀ i j, adj (L.get i) (L.get j) = true ↔ G.Adj (e i) (e j)) (p : SubData) :
    p ∈ subdivisionVertices L adj ↔ ∃ w : Index G, codeSub e G w = p := by
  constructor
  · unfold subdivisionVertices
    rw [List.mem_append]
    rintro (old | subdivided)
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp old
      let a : Fin L.length := ⟨i, List.mem_range.mp inside⟩
      refine ⟨.inl (e a), ?_⟩
      simp [codeSub, a]
    · obtain ⟨⟨i, j⟩, inside, rfl⟩ := List.mem_map.mp subdivided
      simp only [indexedEdges, List.mem_filter, mem_productList, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at inside
      obtain ⟨⟨iBound, jBound⟩, order, bit⟩ := inside
      let a : Fin L.length := ⟨i, iBound⟩
      let b : Fin L.length := ⟨j, jBound⟩
      have edge : G.Adj (e a) (e b) := by
        apply (correct a b).mp
        change adj L[i] L[j] = true
        simpa only [List.getElem?_eq_getElem iBound, List.getElem?_eq_getElem jBound, Option.getD_some] using bit
      let w : G.edgeSet := ⟨s(e a, e b), edge⟩
      have h := sorted_mk e (i := a) (j := b) (Nat.le_of_lt order)
      exact ⟨.inr w, congrArg edgeIndex (Prod.ext (congrArg Fin.val h.1) (congrArg Fin.val h.2))⟩
  · rintro ⟨p | a, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨_, List.mem_range.mpr (e.symm p).isLt, rfl⟩)
    · let i := (sorted e a.val).inf
      let j := (sorted e a.val).sup
      have edge : G.Adj (e i) (e j) := by
        have h := a.property
        rw [sorted_repr e a.val] at h
        exact h
      have order : i ≤ j := Sym2.inf_le_sup _
      have distinct : i ≠ j := fun h => G.ne_of_adj edge (congrArg e h)
      have before : i < j := lt_of_le_of_ne order distinct
      have iBound := i.isLt
      have jBound := j.isLt
      have bit := (correct i j).mpr edge
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨(i.val, j.val), ?_, rfl⟩
      simp only [indexedEdges, List.mem_filter, mem_productList, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, List.getElem?_eq_getElem iBound, List.getElem?_eq_getElem jBound, Option.getD_some]
      exact ⟨⟨iBound, jBound⟩, before, bit⟩

def subAdjacent (x y : SubData) : Bool :=
  if x.1 = 0 then
    if y.1 = 1 then decide (x.2.1 = y.2.1) || decide (x.2.1 = y.2.2) else false
  else if y.1 = 0 then decide (y.2.1 = x.2.1) || decide (y.2.1 = x.2.2) else false

@[fun_prop] theorem subAdjacent_poly : Poly (fun p : SubData × SubData => subAdjacent p.1 p.2) := by
  unfold subAdjacent
  fun_prop

@[fun_prop] theorem subAdjacent_comp_poly {C : Type} [Coding C] {f g : C → SubData}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => subAdjacent (f x) (g x)) := subAdjacent_poly.comp (hf.pair hg)

private theorem endpoint_iff (v : V) (a : G.edgeSet) :
    ((e.symm v).val = (sorted e a.val).inf.val ∨ (e.symm v).val = (sorted e a.val).sup.val) ↔ v ∈ a.val := by
  let i := (sorted e a.val).inf
  let j := (sorted e a.val).sup
  have translate (k : Fin L.length) : (e.symm v).val = k.val ↔ v = e k := by
    constructor
    · intro h
      simpa using congrArg e (Fin.ext h)
    · intro h
      rw [h, Equiv.symm_apply_apply]
  change ((e.symm v).val = i.val ∨ (e.symm v).val = j.val) ↔ v ∈ a.val
  rw [translate, translate, sorted_repr e a.val]
  simp [Sym2.mem_iff, i, j]

theorem subAdjacent_correct (x y : Index G) :
    subAdjacent (codeSub e G x) (codeSub e G y) = true ↔ (VIGSubdivision.subdivision G).Adj x y := by
  rcases x with x | a <;> rcases y with y | b
  · change _ ↔ False
    simp [subAdjacent, codeSub, oldIndex]
  · change (decide ((e.symm x).val = (sorted e b.val).inf.val) ||
      decide ((e.symm x).val = (sorted e b.val).sup.val)) = true ↔ x ∈ b.val
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using
      (show _ ↔ x ∈ b.val from endpoint_iff e G x b)
  · change (decide ((e.symm y).val = (sorted e a.val).inf.val) ||
      decide ((e.symm y).val = (sorted e a.val).sup.val)) = true ↔ y ∈ a.val
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using
      (show _ ↔ y ∈ a.val from endpoint_iff e G y a)
  · change _ ↔ False
    simp [subAdjacent, codeSub, edgeIndex]

end Semantics
end RSGPaper.VIGIndexedSubdivision

/- From Work_VIGIndexedStrip.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGIndexedStrip

open RSGRecognition OAI.MetricKMedian.Binary.Automatic
open RSGPaper.VIGIndexedSubdivision RSGPaper.VIGNumericVertices RSGPaper.VIGSATParser

abbrev StripData := Bool × ℕ × SubData

def copiedSub (p : SubData) : ℕ × SubData := (0, p)
def stripPoint (p : ℕ × ℕ) : ℕ × SubData := (1, p.1, p.2, 0)

@[fun_prop] theorem copiedSub_poly : Poly copiedSub := by unfold copiedSub; fun_prop
@[fun_prop] theorem stripPoint_poly : Poly stripPoint := by unfold stripPoint; fun_prop

def stripData (d : ℕ) (vs : List SubData) : List StripData :=
  List.product [false, true]
    (vs.map copiedSub ++ (List.product [0, 1] (List.range (d + 1))).map stripPoint)

@[fun_prop] theorem stripData_poly (d : ℕ) : Poly (stripData d) := by
  unfold stripData
  fun_prop

theorem stripData_nodup (d : ℕ) (vs : List SubData) (unique : vs.Nodup) : (stripData d vs).Nodup := by
  have layers : ([false, true] : List Bool).Nodup := by decide
  have sides : ([0, 1] : List ℕ).Nodup := by decide
  have copy_inj : Function.Injective copiedSub := fun _ _ e => congrArg Prod.snd e
  have strip_inj : Function.Injective stripPoint := fun _ _ e =>
    congrArg (fun x : ℕ × SubData => (x.2.1, x.2.2.1)) e
  refine layers.product ((unique.map copy_inj).append
    ((sides.product List.nodup_range).map strip_inj) ?_)
  intro x old new
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp old
  obtain ⟨_, _, same⟩ := List.mem_map.mp new
  exact Nat.one_ne_zero (congrArg Prod.fst same)

section Semantics

variable {A V : Type} [Inhabited A] {L : List A} (e : Fin L.length ≃ V) (G : SimpleGraph V)

def codeStrip (d : ℕ) : VIGStrip.Vertex (Index G) d → StripData
  | .inl (b, v) => (b, copiedSub (codeSub e G v))
  | .inr (b, k, i) => (b, stripPoint (k.toNat, i.val))

theorem codeStrip_injective (d : ℕ) : Function.Injective (codeStrip e G d) := by
  rintro (⟨b, a⟩ | ⟨b, k, i⟩) (⟨c, x⟩ | ⟨c, l, j⟩) same
  · have layer : b = c := congrArg Prod.fst same
    have sub : a = x := codeSub_injective e G (congrArg (fun p : StripData => p.2.2) same)
    exact congrArg Sum.inl (Prod.ext layer sub)
  · exact (Nat.zero_ne_one (congrArg (fun p : StripData => p.2.1) same)).elim
  · exact (Nat.one_ne_zero (congrArg (fun p : StripData => p.2.1) same)).elim
  · have layer : b = c := congrArg Prod.fst same
    have pairNat : k.toNat = l.toNat := congrArg (fun p : StripData => p.2.2.1) same
    have pairBit : k = l := by cases k <;> cases l <;> simp_all
    have index : i = j := Fin.ext (congrArg (fun p : StripData => p.2.2.2.1) same)
    exact congrArg Sum.inr (Prod.ext layer (Prod.ext pairBit index))

theorem mem_stripData (d : ℕ) (adj : A → A → Bool)
    (correct : ∀ i j, adj (L.get i) (L.get j) = true ↔ G.Adj (e i) (e j)) (p : StripData) :
    p ∈ stripData d (subdivisionVertices L adj) ↔
      ∃ x : VIGStrip.Vertex (Index G) d, codeStrip e G d x = p := by
  constructor
  · rcases p with ⟨layer, p⟩
    simp only [stripData, mem_productList, List.mem_append]
    rintro ⟨_, old | new⟩
    · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp old
      obtain ⟨x, rfl⟩ := (mem_subdivisionVertices e G adj correct a).mp inside
      exact ⟨.inl (layer, x), rfl⟩
    · obtain ⟨⟨k, i⟩, inside, rfl⟩ := List.mem_map.mp new
      simp only [mem_productList, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at inside
      have bit : ∃ z : Bool, z.toNat = k := by
        rcases inside.1 with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      obtain ⟨b, rfl⟩ := bit
      exact ⟨.inr (layer, b, ⟨i, inside.2⟩), rfl⟩
  · rintro ⟨⟨layer, a⟩ | ⟨layer, k, i⟩, rfl⟩
    · unfold stripData
      apply mem_productList.mpr
      refine ⟨by cases layer <;> simp, List.mem_append_left _ ?_⟩
      exact List.mem_map.mpr ⟨_, (mem_subdivisionVertices e G adj correct _).mpr ⟨a, rfl⟩, rfl⟩
    · unfold stripData
      apply mem_productList.mpr
      refine ⟨by cases layer <;> simp, List.mem_append_right _ ?_⟩
      exact List.mem_map.mpr ⟨_, mem_productList.mpr ⟨by cases k <;> simp, List.mem_range.mpr i.isLt⟩, rfl⟩

def touches (u v : ℕ) (p : SubData) : Bool :=
  decide (p.1 = 0) && (decide (p.2.1 = u) || decide (p.2.1 = v))

@[fun_prop] theorem touches_poly (u v : ℕ) : Poly (touches u v) := by
  unfold touches
  fun_prop

def stripAdjacent (u v : ℕ) (x y : StripData) : Bool :=
  if x.2.1 = 0 then
    if y.2.1 = 0 then subAdjacent x.2.2 y.2.2
    else (x.1 == y.1) && touches u v x.2.2
  else if y.2.1 = 0 then (y.1 == x.1) && touches u v y.2.2 else false

@[fun_prop] theorem stripAdjacent_poly (u v : ℕ) : Poly (fun p : StripData × StripData => stripAdjacent u v p.1 p.2) := by
  unfold stripAdjacent
  fun_prop

private theorem touches_correct (u v : V) (x : Index G) :
    touches (e.symm u).val (e.symm v).val (codeSub e G x) = true ↔
      VIGStrip.endpoint (.inl u) (.inl v) x := by
  rcases x with x | a
  · change (decide ((e.symm x).val = (e.symm u).val) ||
      decide ((e.symm x).val = (e.symm v).val)) = true ↔
        (Sum.inl x : Index G) = .inl u ∨ (Sum.inl x : Index G) = .inl v
    simp only [Bool.or_eq_true, decide_eq_true_eq, Sum.inl.injEq, ← Fin.ext_iff, e.symm.injective.eq_iff]
  · simp [touches, codeSub, edgeIndex, VIGStrip.endpoint]

theorem stripAdjacent_correct (u v : V) (d : ℕ) (x y : VIGStrip.Vertex (Index G) d) :
    stripAdjacent (e.symm u).val (e.symm v).val (codeStrip e G d x) (codeStrip e G d y) = true ↔
      (VIGStrip.stripGraph (VIGSubdivision.subdivision G) (.inl u) (.inl v) d).Adj x y := by
  rcases x with ⟨b, a⟩ | ⟨b, k, i⟩ <;> rcases y with ⟨c, x⟩ | ⟨c, l, j⟩
  · exact subAdjacent_correct e G a x
  · change _ ↔ b = c ∧ VIGStrip.endpoint (.inl u) (.inl v) a
    simp [stripAdjacent, codeStrip, copiedSub, stripPoint, touches_correct, beq_iff_eq]
  · change _ ↔ c = b ∧ VIGStrip.endpoint (.inl u) (.inl v) x
    simp [stripAdjacent, codeStrip, copiedSub, stripPoint, touches_correct, beq_iff_eq]
  · change _ ↔ False
    simp [stripAdjacent, codeStrip, stripPoint]

end Semantics

def stripWord {A : Type} [Inhabited A] (L : List A) (edges : A → A → Bool) (d u v : ℕ) : Word :=
  VIGGraphWord.encode (stripData d (subdivisionVertices L edges)) (stripAdjacent u v)

@[fun_prop] theorem encode_poly {A C : Type} [Coding A] [Coding C] [Inhabited A]
    {L : C → List A} {adj : C → A → A → Bool}
    (ls : Poly L) (test : Poly (fun p : C × A × A => adj p.1 p.2.1 p.2.2)) :
    Poly (fun x => VIGGraphWord.encode (L x) (adj x)) := by
  have ones : Poly (fun _ : C × A => true) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := C × A) (β := Bool) true
  have head : Poly (fun x => (L x).map (fun _ => true)) := Poly.list_map ones ls
  have entry : Poly (fun p : (C × A) × A => adj p.1.1 p.1.2 p.2) :=
    test.comp ((Poly.fst.comp Poly.fst).pair ((Poly.snd.comp Poly.fst).pair Poly.snd))
  have row := Poly.list_map (f := fun (p : C × A) j => adj p.1 p.2 j) entry
    (ls.comp (Poly.fst : Poly (Prod.fst : C × A → C)))
  have matrix := Poly.list_flatMap (f := fun c i => (L c).map (adj c i)) row ls
  have delimiter : Poly (fun _ : C => [false]) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := C) (β := Word) [false]
  have program := Poly.list_append.comp ((Poly.list_append.comp (head.pair delimiter)).pair matrix)
  exact ⟨program.program.congr _ (fun _ => by simp [VIGGraphWord.encode, List.append_assoc])⟩

@[fun_prop] theorem stripWord_poly {A C : Type} [Coding A] [Coding C] [Inhabited A] [Inhabited C]
    {L : C → List A} {adj : C → A → A → Bool}
    (ls : Poly L) (test : Poly (fun p : C × A × A => adj p.1 p.2.1 p.2.2)) (d u v : ℕ) :
    Poly (fun x => stripWord (L x) (adj x) d u v) := by
  exact encode_poly ((stripData_poly d).comp (subdivisionVertices_poly ls test))
    ((stripAdjacent_poly u v).comp (Poly.snd : Poly (Prod.snd : C × StripData × StripData → StripData × StripData)))

theorem stripWord_spec {A V : Type} [Inhabited A] (L : List A) (adj : A → A → Bool)
    (e : Fin L.length ≃ V) (G : SimpleGraph V)
    (correct : ∀ i j, adj (L.get i) (L.get j) = true ↔ G.Adj (e i) (e j)) (d : ℕ) (u v : V)
    (connected : (VIGStrip.stripGraph (VIGSubdivision.subdivision G) (.inl u) (.inl v) d).Connected)
    (bipartite : (VIGStrip.stripGraph (VIGSubdivision.subdivision G) (.inl u) (.inl v) d).IsBipartite)
    (bound : ℕ)
    (bounded : ∀ x, ((VIGStrip.stripGraph (VIGSubdivision.subdivision G) (.inl u) (.inl v) d).neighborSet x).ncard ≤ bound) :
    VIGGraphWord.Promise bound (stripWord L adj d (e.symm u).val (e.symm v).val) ∧
      (vigLanguage (stripWord L adj d (e.symm u).val (e.symm v).val) ↔
        IsVIG (VIGStrip.stripGraph (VIGSubdivision.subdivision G) (.inl u) (.inl v) d)) := by
  let vertices := stripData d (subdivisionVertices L adj)
  have nodup := stripData_nodup d _ (subdivisionVertices_nodup L adj)
  let enumerate := VIGGraphWord.enumerationOfCodes vertices nodup (codeStrip e G d)
    (codeStrip_injective e G d) (mem_stripData e G d adj correct)
  have labels (i : Fin vertices.length) : codeStrip e G d (enumerate i) = vertices.get i :=
    VIGGraphWord.enumerationOfCodes_get vertices nodup _ _ _ i
  refine VIGGraphWord.encode_spec vertices _ enumerate _ (fun i j => ?_) bound connected bipartite bounded
  rw [← labels i, ← labels j]
  exact stripAdjacent_correct e G u v d _ _

end RSGPaper.VIGIndexedStrip

/- From Work_VIGRecognitionReduction.lean. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGRecognitionReduction

open RSGRecognition RSGPaper.VIGFormulaGadget RSGPaper.VIGSATParser
open RSGPaper.VIGNumericVertices RSGPaper.VIGIndexedStrip
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def nonemptyClauses (cs : Clauses) : Clauses :=
  if cs.isEmpty then [((0, true), (0, true), (0, true))] else cs

@[fun_prop] theorem nonemptyClauses_poly : Poly nonemptyClauses := by
  unfold nonemptyClauses
  fun_prop

theorem nonemptyClauses_nonempty (cs : Clauses) : 0 < (nonemptyClauses cs).length := by
  cases cs <;> simp [nonemptyClauses]

theorem nonemptyClauses_sat (cs : Clauses) :
    Satisfiable (toFormula (nonemptyClauses cs)) ↔ Satisfiable (toFormula cs) := by
  cases cs with
  | nil =>
    constructor <;> intro _
    · exact ⟨fun _ => false, fun c mem => by simp [toFormula] at mem⟩
    · refine ⟨fun _ => true, ?_⟩
      intro c mem
      have eq : c = toClause ((0, true), (0, true), (0, true)) := by
        simpa [toFormula, nonemptyClauses] using mem
      subst c
      exact ⟨0, rfl⟩
  | cons c cs => simp [nonemptyClauses]

theorem uncoloredEquiv_originalIndex (cs : Clauses) (p : VIGColoredGadget.Point (Block (toFormula cs))) :
    ((uncoloredEquiv cs).symm (.inl p)).val = pointNumber _ p := by
  let n := pointNumber (toFormula cs) p
  have firstBound : n < ((vertexNumbers cs).map oldData).length := by
    simpa [n, vertexNumbers_eq, toFormula] using pointNumber_lt (toFormula cs) p
  have allBound : n < (uncoloredVertices cs).length := by
    unfold uncoloredVertices
    rw [List.length_append]
    omega
  let i : Fin (uncoloredVertices cs).length := ⟨n, allBound⟩
  have get : (uncoloredVertices cs).get i = oldData n := by
    have rangeBound : n < (List.range (4176 * cs.length)).length := by
      simpa only [List.length_map, vertexNumbers_eq] using firstBound
    have base : (vertexNumbers cs)[n]? = some n := by
      rw [vertexNumbers_eq, List.getElem?_eq_getElem rangeBound, List.getElem_range]
    have observed : (uncoloredVertices cs)[n]? = some (oldData n) := by
      rw [uncoloredVertices, List.getElem?_append_left firstBound, List.getElem?_map, base]
      rfl
    have check : (uncoloredVertices cs)[n]? = some ((uncoloredVertices cs).get i) :=
      List.getElem?_eq_getElem allBound
    exact Option.some.inj (check.symm.trans observed)
  have image : uncoloredEquiv cs i = .inl p := by
    apply codeUncolored_injective (toFormula cs)
    exact (uncoloredEquiv_get cs i).trans get
  have index := congrArg (uncoloredEquiv cs).symm image
  rw [Equiv.symm_apply_apply] at index
  exact congrArg Fin.val index.symm

def compileClauses (cs : Clauses) : RSGRecognition.Word :=
  stripWord (uncoloredVertices cs) (uncoloredAdjacent cs) 71 2080 2081

@[fun_prop] theorem compileClauses_poly : Poly compileClauses :=
  stripWord_poly uncoloredVertices_poly uncoloredAdjacent_poly 71 2080 2081

theorem compileClauses_correct (cs : Clauses) (nonempty : 0 < cs.length) :
    VIGGraphWord.Promise 286 (compileClauses cs) ∧
      (vigLanguage (compileClauses cs) ↔ Satisfiable (toFormula cs)) := by
  let F := toFormula cs
  let chosen : ClauseIndex F := ⟨0, by simpa [F, toFormula] using nonempty⟩
  let u : VIGColorRemoval.Vertex (vertexColor F) := .inl (markerPort F chosen 0)
  let v : VIGColorRemoval.Vertex (vertexColor F) := .inl (markerPort F chosen 1)
  have markLeft : ((uncoloredEquiv cs).symm u).val = 2080 := by
    rw [uncoloredEquiv_originalIndex]
    rfl
  have markRight : ((uncoloredEquiv cs).symm v).val = 2081 := by
    rw [uncoloredEquiv_originalIndex]
    rfl
  have adj (i j : Fin (uncoloredVertices cs).length) :
      uncoloredAdjacent cs ((uncoloredVertices cs).get i) ((uncoloredVertices cs).get j) = true ↔
        (uncoloredGraph F).Adj (uncoloredEquiv cs i) (uncoloredEquiv cs j) := by
    rw [← uncoloredEquiv_get cs i, ← uncoloredEquiv_get cs j]
    exact uncoloredAdjacent_correct cs (uncoloredEquiv cs i) (uncoloredEquiv cs j)
  have h := reductionGraph_spec F chosen
  have compiled := stripWord_spec (uncoloredVertices cs) (uncoloredAdjacent cs)
    (uncoloredEquiv cs) (uncoloredGraph F) adj 71 u v h.1 h.2.1 286 h.2.2.1
  rw [markLeft, markRight] at compiled
  exact ⟨compiled.1, compiled.2.trans h.2.2.2⟩

private def noGraph : SimpleGraph (Fin 2) := ⊤

private def noGraph_dec : DecidableRel noGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j))

def noWord : RSGRecognition.Word := graphWord noGraph noGraph_dec

theorem noWord_promise : VIGGraphWord.Promise 286 noWord := by
  refine ⟨2, noGraph, noGraph_dec, rfl, ?_, ?_, ?_⟩
  · refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨0, ?_⟩
    intro v
    by_cases same : v = 0
    · subst v
      rfl
    · have edge : noGraph.Adj 0 v := Ne.symm same
      exact edge.reachable
  · refine ⟨SimpleGraph.Coloring.mk id ?_⟩
    intro x y edge
    exact edge
  · intro v
    have size := Set.ncard_le_card (noGraph.neighborSet v)
    rw [Nat.card_fin] at size
    exact size.trans (by decide)

theorem noWord_not_vig : ¬ vigLanguage noWord := by
  rw [noWord, VIGGraphWord.vigLanguage_graphWord]
  intro vig
  obtain ⟨f, _, _, fixed, moved⟩ := vig 0
  have incident : noGraph.Adj 0 1 := by change (0 : Fin 2) ≠ 1; decide
  have movesOne := moved 1 incident
  generalize image : f.val 1 = v
  fin_cases v
  · have both : f.val 1 = f.val 0 := image.trans fixed.symm
    exact (by decide : (1 : Fin 2) ≠ 0) (f.val.injective both)
  · exact movesOne image

def reduce (w : RSGRecognition.Word) : RSGRecognition.Word :=
  if canonical w then compileClauses (nonemptyClauses (parse w)) else noWord

theorem reduce_polytime : PolyTime wordEncoding.encode reduce := by
  have fallback : Poly (fun _ : RSGRecognition.Word => noWord) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := RSGRecognition.Word) (β := RSGRecognition.Word) noWord
  have time : Poly reduce :=
    Poly.ite canonical_poly (compileClauses_poly.comp (nonemptyClauses_poly.comp parse_poly)) fallback
  exact ⟨(BooleanLists.packProgram.comp (time.program.comp BooleanLists.unpackProgram)).stock⟩

theorem reduce_promise (w : RSGRecognition.Word) : VIGGraphWord.Promise 286 (reduce w) := by
  unfold reduce
  split
  · exact (compileClauses_correct _ (nonemptyClauses_nonempty _)).1
  · exact noWord_promise

theorem reduce_correct (w : RSGRecognition.Word) : threeSAT w ↔ vigLanguage (reduce w) := by
  rw [threeSAT_iff_canonical]
  by_cases valid : canonical w = true
  · rw [reduce, if_pos valid, (compileClauses_correct _ (nonemptyClauses_nonempty _)).2, nonemptyClauses_sat]
    exact ⟨And.right, fun sat => ⟨valid, sat⟩⟩
  · rw [reduce, if_neg valid]
    exact ⟨fun h => (valid h.1).elim, fun h => (noWord_not_vig h).elim⟩

theorem vig_hard_on_connected_bipartite_degree_286 : NPHardOn (VIGGraphWord.Promise 286) vigLanguage := by
  intro L inNP
  obtain ⟨g, ⟨gTime⟩, gCorrect⟩ := three_sat_hard L inNP
  obtain ⟨rTime⟩ := reduce_polytime
  exact ⟨reduce ∘ g, Turing.TM2ComputableInPolyTime.comp_of_polytime gTime rTime,
    fun w => reduce_promise (g w), fun w => (gCorrect w).trans (reduce_correct (g w))⟩

end RSGPaper.VIGRecognitionReduction

theorem solution : RSGRecognition.InNP RSGPaper.vigLanguage ∧
    ∃ Δ : ℕ, RSGPaper.NPHardOn (RSGPaper.VIGGraphWord.Promise Δ) RSGPaper.vigLanguage :=
  ⟨RSGPaper.prop_3_3_recognition_in_np.1,
    286, RSGPaper.VIGRecognitionReduction.vig_hard_on_connected_bipartite_degree_286⟩
