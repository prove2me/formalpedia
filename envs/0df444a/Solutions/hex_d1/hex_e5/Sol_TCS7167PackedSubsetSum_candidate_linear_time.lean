-- Prove2me | solution 1 for TCS7167PackedSubsetSum.candidate_linear_time
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:42:48.921351+00:00
-- url     : https://prove2.me/submissions/d753a1ec-2686-41cb-91e9-2ba8706a6301

import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
import Definitions.hex_49.hex_fc.Def_TCS7167_RowFormat

namespace AtlasLengthPrefix
open Atlas500.B

private abbrev State (M : TM) := Fin (M.states + 1)
private abbrev Tape (M : TM) := Fin (M.tapes + 1)
private abbrev Cell (M : TM) := Fin (M.symbols + 3)

private def liftQ {M : TM} (q : State M) : Fin (M.states + 2 + 1) :=
  ⟨q.val + 2, by have := q.isLt; omega⟩

private def liftAction {M : TM} :
    Action (State M) (Cell M) (Tape M) →
    Action (Fin (M.states + 2 + 1)) (Cell M) (Tape M)
  | .halt => .halt
  | .step q wr mv out => .step (liftQ q) wr mv out

private def onInput {M : TM} (mv : Move) (i : Tape M) : Move :=
  if i = 0 then mv else .stay

/-- Two fresh states read the input without altering any tape, emit its unary
length and a delimiter, and rewind before transferring control. -/
def wrap (M : TM) : TM where
  states := M.states + 2
  symbols := M.symbols
  tapes := M.tapes
  table q read coin :=
    if q.val = 0 then
      if read 0 = 0 then .step 1 read (onInput (M := M) .left) (some false)
      else .step 0 read (onInput (M := M) .right) (some true)
    else if q.val = 1 then
      if read 0 = 0 then .step (liftQ (M := M) 0) read (onInput (M := M) .right) none
      else .step 1 read (onInput (M := M) .left) none
    else liftAction (M.table ⟨q.val-2, by have := q.isLt; omega⟩ read coin)

private def lifted {M : TM} (s : Config M) (rev : Word) : Config (wrap M) where
  q := liftQ s.q
  head := s.head
  cells := s.cells
  revOutput := s.revOutput ++ rev

private theorem relay (M : TM) (t : ℕ) (r : ℕ → Bool) (s : Config M) (rev : Word) :
    sim (wrap M) t r (lifted s rev) =
      (sim M t r s).map (fun w => rev.reverse ++ w) := by
  induction t generalizing r s with
  | zero => rfl
  | succ t ih =>
    unfold sim
    simp only [lifted, wrap, liftQ, Nat.add_eq_zero_iff, and_false, Nat.reduceEqDiff,
      ↓reduceIte, Nat.add_sub_cancel]
    cases h : M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | halt => simp [liftAction, List.reverse_append]
    | step q wr mv out =>
      simp only [liftAction]
      rw [← List.append_assoc]
      exact ih (fun j => r (j+1)) ⟨q, (fun i => match mv i with
        | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1),
        (fun i j => if j = s.head i then wr i else s.cells i j), out.toList ++ s.revOutput⟩

private def pos {M : TM} (j : ℤ) (i : Tape M) : ℤ := if i = 0 then j else 0
private def scanCfg (M : TM) (w : Word) (q : Fin (M.states+2+1)) (j : ℤ) (rev : Word) :
    Config (wrap M) := ⟨q, pos (M := M) j, (initial M w).cells, rev⟩

private theorem sameWrite {M : TM} (cells : Tape M → ℤ → Cell M) (head : Tape M → ℤ) :
    (fun i j => if j = head i then cells i (head i) else cells i j) = cells := by
  funext i j
  split <;> simp_all

private theorem seek_right {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .right i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j+1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem seek_left {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .left i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j-1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem activeCell (M : TM) (w : Word) (j : ℕ) (hj : j < w.length) :
    (initial M w).cells 0 (pos (M := M) j 0) ≠ 0 := by
  simp [initial, pos, List.getElem?_eq_getElem hj]
  cases w[j] <;> intro h <;> have hv := congrArg Fin.val h <;> simp [Nat.mod_eq_of_lt (by omega : 2 < M.symbols+3)] at hv

private theorem scanOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 0 (j+1 : ℤ) (true :: rev)) := by
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_right (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem scanEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 w.length rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((w.length:ℤ)-1) (false :: rev)) := by
  have hz : (initial M w).cells 0 (pos (M := M) w.length 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, hz, Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) w.length
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 (-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  have hz : (initial M w).cells 0 (pos (M := M) (-1) 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, hz,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  change Config.mk _ _ _ _ = Config.mk _ _ _ _
  congr 1
  · exact (seek_right (M := M) (-1)).trans (by funext i; simp [pos, initial])
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewind (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j ≤ w.length) :
    sim (wrap M) (t+1+j) (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  induction j with
  | zero => simpa using rewindEnd M w t rev
  | succ j ih =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    exact (rewindOne M w j (t+1+j) rev (by omega)).trans (ih (by omega))

private theorem scan (M : TM) (w : Word) (j left t : ℕ) (rev : Word) (hj : j+left = w.length) :
    sim (wrap M) (t+left) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 w.length (List.replicate left true ++ rev)) := by
  induction left generalizing j rev with
  | zero => simpa using congrArg (fun (a : ℕ) => sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 a rev)) hj
  | succ left ih =>
    rw [← Nat.add_assoc, scanOne M w j (t+left) rev (by omega)]
    simpa [List.replicate_succ', List.append_assoc] using
      ih (j+1) (true::rev) (by omega)

/-- Exact overhead, including the empty input case and timeouts. -/
theorem wrap_det (M : TM) (w : Word) (t : ℕ) :
    det (wrap M) w (t + 2*(w.length+1)) =
      (det M w t).map (fun y => List.replicate w.length true ++ false :: y) := by
  let n := w.length
  have hi : initial (wrap M) w = scanCfg M w 0 0 [] := by
    unfold initial scanCfg
    congr 1
    funext i
    simp [pos]
  unfold det
  rw [hi, show t+2*(w.length+1) = (t+1+w.length+1)+w.length by omega]
  rw [show (0:ℤ) = (↑(0:ℕ):ℤ) by rfl,
    scan M w 0 w.length (t+1+w.length+1) [] (by omega)]
  rw [scanEnd, rewind M w w.length t _ le_rfl, relay]
  simp [List.reverse_cons, List.append_assoc]

private theorem sim_more (M : TM) (t u : ℕ) (htu : t ≤ u) (r : ℕ → Bool)
    (s : Config M) (y : Word) (h : sim M t r s = some y) : sim M u r s = some y := by
  induction t generalizing u r s with
  | zero => simp [sim] at h
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      simp only [sim] at h ⊢
      split at h
      · exact h
      · exact ih u (by omega) _ _ h

theorem fp_length_prefix (f : Word → Word) (hf : FP f) :
    FP (fun w => List.replicate w.length true ++ false :: f w) := by
  obtain ⟨M,B,k,hM⟩ := hf
  refine ⟨wrap M, B+2, k+1, fun w => ?_⟩
  have enough : polyBound B k w.length + 2*(w.length+1) ≤ polyBound (B+2) (k+1) w.length := by
    unfold polyBound
    rw [pow_succ, Nat.add_mul]
    have hpow : 1 ≤ (w.length+1)^k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (B*(w.length+1)^k) (Nat.le_add_left 1 w.length),
      Nat.mul_le_mul_right (w.length+1) hpow]
  apply sim_more _ _ _ enough
  change det (wrap M) w _ = _
  rw [wrap_det, hM]
  rfl

end AtlasLengthPrefix

namespace AtlasBitStacks
open Atlas500.B

private abbrev Phase (Q : Type) (t : ℕ) := Q ⊕ (Q × (Fin (t+1) → Option Bool))

private noncomputable def code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := by
  classical
  haveI : Nonempty (Phase Q t) := ⟨Sum.inl q⟩
  let e : Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := (Fintype.equivFin (Phase Q t)).trans (finCongr (by have := Fintype.card_pos (α := Phase Q t); omega))
  exact e.trans (Equiv.swap (e (Sum.inl q)) 0)

private theorem start_code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    code (t := t) q (Sum.inl q) = 0 := by simp [code]

private def letter : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private def decode (b : Fin 3) : Option Bool :=
  if b = 0 then none else some (b = 2)

private theorem decode_letter (b : Option Bool) : decode (letter b) = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

private def dir : Edit → Move
  | .keep => .stay
  | .pop => .right
  | .push _ => .left

private def pending : Edit → Option Bool
  | .push b => some b
  | _ => none

private def resultCell (b : Option Bool) (old : Fin 3) : Fin 3 :=
  match b with
  | none => old
  | some x => letter (some x)

noncomputable def compile {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) : TM where
  states := Fintype.card (Phase Q t) - 1
  tapes := t
  symbols := 0
  table := fun state read _ =>
    match (code P.start).symm state with
    | .inl q =>
      match P.table q (fun i => decode (read i)) with
      | none => .halt
      | some (next,cmd,out) =>
        .step (code P.start (.inr (next, fun i => pending (cmd i))))
          read (fun i => dir (cmd i)) out
    | .inr (q,writes) =>
      .step (code P.start (.inl q)) (fun i => resultCell (writes i) (read i))
        (fun _ => .stay) none

private def offset (p : ℤ) : Edit → ℤ
  | .keep => p
  | .pop => p+1
  | .push _ => p-1

/-- A stack is read starting at its head and continuing to the right. Cells
strictly to its left are unrestricted, so a push can reuse any such cell. -/
private def Represents (w : Word) (p : ℤ) (cells : ℤ → Fin 3) : Prop :=
  ∀ j : ℕ, cells (p+j) = letter (w[j]?)

private theorem edit_correct (w : Word) (p : ℤ) (c : ℤ → Fin 3)
    (h : Represents w p c) (e : Edit) :
    let p' := offset p e
    Represents (e.apply w) p' (fun x =>
      if x = p' then resultCell (pending e) (c p') else c x) := by
  intro p' j
  cases e with
  | keep =>
    simp only [p', offset, Edit.apply, pending, resultCell]
    split
    · rename_i he
      simpa [he] using h j
    · exact h j
  | pop =>
    simp only [p', offset, Edit.apply, pending, resultCell, List.getElem?_tail]
    have ha : p + 1 + ↑j = p + ↑(j+1) := by omega
    rw [ha]
    split
    · rename_i he
      rw [← he]; exact h (j+1)
    · exact h _
  | push b =>
    cases j with
    | zero => simp [p', offset, Edit.apply, pending, resultCell]
    | succ j =>
      have he : p - 1 + ↑(j+1) ≠ p-1 := by omega
      simpa only [p', offset, Edit.apply, List.getElem?_cons_succ, if_neg (by omega : p + (j:ℤ) ≠ p-1),
        show p-1+↑(j+1) = p+↑j by omega] using h j

private def changeCfg {M : TM} (s : Config M) (q : Fin (M.states+1))
    (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move)
    (out : Option Bool) : Config M :=
  ⟨q, fun i => match mv i with
    | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1,
   fun i j => if j = s.head i then wr i else s.cells i j, out.toList ++ s.revOutput⟩

private theorem step_sim {M : TM} (s : Config M) (fuel : ℕ) {q wr mv out}
    (h : M.table s.q (fun i => s.cells i (s.head i)) false = .step q wr mv out) :
    sim M (fuel+1) (fun _ => false) s =
    sim M fuel (fun _ => false) (changeCfg s q wr mv out) := by
  rw [sim, h]
  rfl

private theorem simulate {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ)
    (q : Q) (bank : Bank t) (s : Config (compile P)) (hq : s.q = code P.start (.inl q))
    (hbank : ∀ i, Represents (bank i) (s.head i) (s.cells i)) :
    sim (compile P) (2*fuel) (fun _ => false) s = run P fuel q bank s.revOutput := by
  induction fuel generalizing q bank s with
  | zero => rfl
  | succ fuel ih =>
    have hread : (fun i : Fin (t+1) => decode (s.cells i (s.head i))) = fun i => (bank i)[0]? := by
      funext i
      rw [show s.cells i (s.head i) = letter ((bank i)[0]?) by change @Eq (Fin 3) _ _; simpa using hbank i 0, decode_letter]
    rw [show 2*(fuel+1) = (2*fuel+1)+1 by omega]
    cases ht : P.table q (fun i => (bank i)[0]?) with
    | none =>
      have hh : (compile P).table s.q (fun i => s.cells i (s.head i)) false = .halt := by
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      simp only [sim, hh, run, ht]
    | some inst =>
      obtain ⟨next,cmd,out⟩ := inst
      let mid := changeCfg s (code P.start (.inr (next, fun i => pending (cmd i))))
        (fun i => s.cells i (s.head i)) (fun i => dir (cmd i)) out
      have first : sim (compile P) (2*fuel+1+1) (fun _ => false) s =
          sim (compile P) (2*fuel+1) (fun _ => false) mid := by
        apply step_sim
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      let finalCfg := changeCfg mid (code P.start (.inl next))
        (fun i => resultCell (pending (cmd i)) (mid.cells i (mid.head i))) (fun _ => .stay) none
      have second : sim (compile P) (2*fuel+1) (fun _ => false) mid =
          sim (compile P) (2*fuel) (fun _ => false) finalCfg := by
        apply step_sim
        simp only [compile, mid, changeCfg, Equiv.symm_apply_apply]
      rw [first, second, run, ht]
      apply ih (s := finalCfg) (hq := rfl)
      intro i
      have hhead : mid.head i = offset (s.head i) (cmd i) := by simp only [mid, changeCfg]; cases cmd i <;> rfl
      have hc (j : ℤ) : mid.cells i j = s.cells i j := by simp [mid, changeCfg]; rintro rfl; rfl
      change Represents _ (mid.head i) (fun j => if j = mid.head i then
        resultCell (pending (cmd i)) (mid.cells i (mid.head i)) else mid.cells i j)
      simp only [hc, hhead]
      exact edit_correct _ _ _ (hbank i) _

theorem compile_det {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ) (w : Word) :
    det (compile P) w (2*fuel) = run P fuel P.start (input t w) [] := by
  apply simulate (s := initial (compile P) w)
  · exact (start_code _).symm
  · intro i j
    change (if i = 0 ∧ (0:ℤ)+↑j ≥ 0 then
        match w[((0:ℤ)+↑j).toNat]? with | none => 0 | some false => 1 | some true => 2
      else 0) = letter ((input t w i)[j]?)
    by_cases hi : i = 0
    · simp [hi, input]
      cases w[j]? with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [hi, input, letter]

theorem fp_of_program {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (B k : ℕ)
    (f : Word → Word) (h : ∀ w, run P (polyBound B k w.length) P.start (input t w) [] = some (f w)) :
    FP f := by
  refine ⟨compile P, 2*B, k, fun w => ?_⟩
  simpa only [polyBound, Nat.mul_assoc] using (compile_det P (polyBound B k w.length) w).trans (h w)

end AtlasBitStacks

namespace AtlasBitStacks
open Atlas500.B

private def pack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    Fin ((p+1)+(q+1)+1) → α := Fin.append (Fin.append a b) (fun _ => c)

private def lhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (p+1)) :=
  x (Fin.castAdd 1 (Fin.castAdd (q+1) i))
private def rhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (q+1)) :=
  x (Fin.castAdd 1 (Fin.natAdd (p+1) i))
private def buf {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) :=
  x (Fin.natAdd ((p+1)+(q+1)) 0)

private theorem observe {p q : ℕ} {α β : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α)
    (f : α → β) : (fun i => f (pack a b c i)) = pack (fun i => f (a i)) (fun i => f (b i)) (f c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem effect {p q : ℕ} (a : Bank p) (b : Bank q) (c : Word)
    (u : Fin (p+1) → Edit) (v : Fin (q+1) → Edit) (e : Edit) :
    (fun i => (pack u v e i).apply (pack a b c i)) =
    pack (fun i => (u i).apply (a i)) (fun i => (v i).apply (b i)) (e.apply c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem keep (w : Word) : Edit.keep.apply w = w := rfl
private theorem pop (b : Bool) (w : Word) : Edit.pop.apply (b::w) = w := rfl

private abbrev Phase' (A B : Type) := A ⊕ (Unit ⊕ B)

private def emitToStack : Option Bool → Edit
  | none => .keep
  | some v => .push v

private def joinPrograms {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q) :
    Program (Phase' A B) (p+1+(q+1)) where
  start := .inl P.start
  table pc top :=
    match pc with
    | .inl a =>
      match P.table a (lhs top) with
      | none => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some (a',ed,o) => some (.inl a', pack ed (fun _ => .keep) (emitToStack o), none)
    | .inr (.inl _) =>
      match buf top with
      | none => some (.inr (.inr Q.start), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some v => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep)
        (fun i => if i = 0 then .push v else .keep) .pop, none)
    | .inr (.inr b) =>
      match Q.table b (rhs top) with
      | none => none
      | some (b',ed,o) => some (.inr (.inr b'), pack (fun _ => .keep) ed .keep, o)

private theorem lpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    lhs (pack a b c) = a := by funext i; simp [lhs,pack]

private theorem rpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    rhs (pack a b c) = b := by funext i; simp [rhs,pack]

private theorem bpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    buf (pack a b c) = c := by simp [buf,pack]

private theorem right_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (current : B) (a : Bank p) (b : Bank q) (rev : Word) :
    run (joinPrograms P Q) fuel (.inr (.inr current)) (pack a b []) rev = run Q fuel current b rev := by
  induction fuel generalizing current b rev with
  | zero => rfl
  | succ fuel ih =>
    simp only [run]
    rw [observe a b [] (fun w : Word => w[0]?)]
    simp only [joinPrograms, rpack]
    cases h : Q.table current (fun i => (b i)[0]?) with
    | none => rfl
    | some instr =>
      obtain ⟨b',ed,out⟩ := instr
      simp only [effect (p := p) (q := q), keep]
      exact ih _ _ _

private theorem transfer {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (a : Bank p) (w stash : Word) :
    run (joinPrograms P Q) (fuel+1+stash.length) (.inr (.inl ())) (pack a (input q w) stash) [] =
      run Q fuel Q.start (input q (stash.reverse ++ w)) [] := by
  induction stash generalizing w with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,run,observe a (input q w) [] (fun w : Word => w[0]?),
      joinPrograms,bpack,List.getElem?_nil,effect (p := p) (q := q),keep,Option.toList_none,List.nil_append,List.reverse_nil]
    exact right_run P Q _ _ _ _ _
  | cons b stash ih =>
    rw [List.length_cons, ← Nat.add_assoc (fuel+1) stash.length 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,bpack,List.getElem?_cons_zero,effect (p := p) (q := q),keep,pop,Option.toList_none,List.nil_append]
    have hb : (fun i : Fin (q+1) => (if i = 0 then Edit.push b else .keep).apply (input q w i)) =
        input q (b::w) := by funext i; by_cases h : i = 0 <;> simp [input,h,Edit.apply]
    rw [hb]
    change run (joinPrograms P Q) _ (.inr (.inl ())) (pack a (input q (b::w)) stash) [] = _
    simpa [List.reverse_cons, List.append_assoc] using ih (b::w)

private theorem run_more {A : Type} {p : ℕ} (P : Program A p) (f g : ℕ) (hfg : f ≤ g)
    (a : A) (st : Bank p) (rev ans : Word) (h : run P f a st rev = some ans) :
    run P g a st rev = some ans := by
  induction f generalizing g a st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem left_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (qt : ℕ) (a : A) (st : Bank p) (rev y ans : Word)
    (hP : run P fuel a st rev = some y)
    (hQ : run Q qt Q.start (input q y) [] = some ans) :
    run (joinPrograms P Q) (qt+1+y.length+fuel) (.inl a) (pack st (input q []) rev) [] = some ans := by
  induction fuel generalizing a st rev with
  | zero => simp [run] at hP
  | succ fuel ih =>
    rw [← Nat.add_assoc (qt+1+y.length) fuel 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,lpack]
    rw [run] at hP
    cases ht : P.table a (fun i => (st i)[0]?) with
    | none =>
      simp only [ht,Option.some.injEq] at hP
      subst y
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      apply run_more (f := qt+1+rev.length) (hfg := by simp)
      exact (transfer P Q qt st [] rev).trans (by simpa using hQ)
    | some instr =>
      obtain ⟨a',ed,out⟩ := instr
      simp only [ht] at hP
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      have ho : (emitToStack out).apply rev = out.toList ++ rev := by cases out <;> rfl
      rw [ho]
      exact ih _ _ _ hP

private theorem run_length {A : Type} {p : ℕ} (P : Program A p) (fuel : ℕ) (q : A) (st : Bank p)
    (rev y : Word) (h : run P fuel q st rev = some y) : y.length ≤ rev.length + fuel := by
  induction fuel generalizing q st rev with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [run] at h
    split at h
    · simp only [Option.some.injEq] at h; subst y; simp
    · rename_i next cmd out ht
      have h' := ih _ _ _ h
      cases out <;> simp_all <;> omega

private theorem initial_packed (p q : ℕ) (w : Word) :
    input (p+1+(q+1)) w = pack (input p w) (input q []) [] := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j
    · have he : Fin.castAdd 1 (Fin.castAdd (q+1) h) = 0 ↔ h = 0 := by
        simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_zero]
      simp [pack, input, he]
    · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this
  · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this

/-- Compile the two-stage pipeline with the specified stack-step budget.
The extra steps copy the output of the first program onto the next input. -/
theorem compile_pipeline {A B : Type} [Fintype A] [Fintype B] {p q : ℕ}
    (P : Program A p) (Q : Program B q) :
    ∃ M : TM, ∀ (w y z : Word) (t u budget : ℕ),
      run P t P.start (input p w) [] = some y →
      run Q u Q.start (input q y) [] = some z →
      u + 1 + y.length + t ≤ budget → det M w (2 * budget) = some z := by
  refine ⟨compile (joinPrograms P Q), fun w y z t u budget hp hq hb => ?_⟩
  rw [compile_det, initial_packed]
  exact run_more _ _ _ hb _ _ _ _ (left_run P Q _ _ _ _ _ _ _ hp hq)

theorem fp_after_stack_formatter {B : Type} [Fintype B] {q : ℕ} (Q : Program B q)
    (f g : Word → Word) (hf : StackFP f) (C d : ℕ)
    (hg : ∀ y, run Q (polyBound C d y.length) Q.start (input q y) [] = some (g y)) :
    FP (fun w => g (f w)) := by
  obtain ⟨n,p,D,k,P,hP⟩ := hf
  apply fp_of_program (joinPrograms P Q) (C*(D+1)^d+1+2*D) (k*d+k)
  intro w
  let X := w.length+1
  let cost := D*X^k
  have hlen : (f w).length ≤ cost := by simpa [cost,X,polyBound] using run_length P _ _ _ _ _ (hP w)
  have h1 : 1 ≤ X^k := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hbound : (f w).length+1 ≤ (D+1)*X^k := by dsimp [cost] at hlen; rw [Nat.add_mul]; omega
  have h := left_run P Q _ _ _ _ _ _ _ (hP w) (hg (f w))
  rw [initial_packed]
  apply run_more _ _ _ _ _ _ _ _ h
  change C*((f w).length+1)^d + 1 + (f w).length + cost ≤ (C*(D+1)^d+1+2*D)*X^(k*d+k)
  have hd : 1 ≤ X^(k*d) := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have h2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound d)
  rw [mul_pow, ← pow_mul] at h2
  rw [pow_add]
  dsimp [cost] at *
  nlinarith [Nat.mul_le_mul_left (C*(D+1)^d*X^(k*d)) h1,
    Nat.mul_le_mul_left (D*X^k) hd, Nat.mul_le_mul_left (X^(k*d)) h1]

end AtlasBitStacks

namespace TCS7167BitEvaluator
open Atlas500.B TCS7167PackedSubsetSum

/-- Add two little-endian rows. Discard the outgoing carry at the fixed
width. The published encoding always supplies rows of equal length. -/
def addRow : Word → Word → Bool → Word
  | a :: as, b :: bs, c =>
    (a ^^ b ^^ c) :: addRow as bs ((a && b) || ((a ^^ b) && c))
  | _, _, _ => []

def number : Word → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * number bs

theorem length_add (a b : Word) (c : Bool) (h : a.length = b.length) :
    (addRow a b c).length = a.length := by
  induction a generalizing b c with
  | nil => simp [addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp only [addRow, List.length_cons]; rw [ih _ _ (by simpa using h)]

private theorem carry_identity (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * ((a && b) || ((a ^^ b) && c)).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The truncated carry is the only discrepancy from ordinary addition. -/
theorem add_exact (a b : Word) (c : Bool) (h : a.length = b.length) :
    ∃ overflow : Bool, number (addRow a b c) + 2^a.length * overflow.toNat =
      number a + number b + c.toNat := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [number, addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨e, he⟩ := ih ys ((x && y) || ((x ^^ y) && c)) (by simpa using h)
      refine ⟨e, ?_⟩
      simp only [number, addRow, List.length_cons, pow_succ]
      nlinarith [carry_identity x y c]

/-- Consume the selector and weights streams. The accumulator keeps the
same width and each selected row triggers one carry pass. -/
def process (m : ℕ) : Word → Word → Word → Word
  | [], _, acc => acc
  | selected :: xs, rows, acc =>
    process m xs (rows.drop m)
      (if selected then addRow (rows.take m) acc false else acc)

def payload (w : Word) : Word :=
  let k := level w.length
  let n := items k
  let m := width k
  let rows := (w.drop n).take (n*m)
  rows ++ process m (w.take n) rows (List.replicate m false)

private theorem sum_digits {m : ℕ} (x : Cube m) :
    number (List.ofFn x) = ∑ j : Fin m, (x j).toNat * 2^j.val := by
  induction m with
  | zero => simp [number]
  | succ m ih =>
    rw [List.ofFn_succ, number, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring

private theorem fin_to_residue {q : ℕ} [NeZero q] (t : Fin q) :
    (ZMod.finEquiv q t) = ((t.val : ℕ) : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    apply Fin.ext
    change t.val = t.val % (q+1)
    exact (Nat.mod_eq_of_lt t.isLt).symm

private theorem residueBits_number (k : ℕ) (x : Cube (width k)) :
    residueBits k x = ((number (List.ofFn x) : ℕ) : Residue k) := by
  rw [sum_digits]
  change ZMod.finEquiv _ (finFunctionFinEquiv (fun j => finTwoEquiv.symm (x j))) = _
  rw [fin_to_residue, finFunctionFinEquiv_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases hx : x j <;> rfl

private theorem zero_number (m : ℕ) : number (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, number, ih]

private theorem add_mod {m : ℕ} {u v : Word} (hu : u.length = m) (hv : v.length = m) :
    (number (addRow u v false) : ZMod (2^m)) = (number u : ZMod (2^m)) + number v := by
  obtain ⟨carry, hc⟩ := add_exact u v false (hu.trans hv.symm)
  simp only [hu, Bool.toNat_false, Nat.add_zero] at hc
  have h := congrArg (fun a : ℕ => (a : ZMod (2^m))) hc
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h

private theorem process_spec {m n : ℕ} (xs : Cube n) (rows : Fin n → Cube m)
    (acc : Word) (ha : acc.length = m) :
    let result := process m (List.ofFn xs) (List.ofFn (fun i => List.ofFn (rows i))).flatten acc
    result.length = m ∧ (number result : ZMod (2^m)) = number acc +
      ∑ i, (if xs i then (number (List.ofFn (rows i)) : ZMod (2^m)) else 0) := by
  induction n generalizing acc with
  | zero => simpa [process] using ha
  | succ n ih =>
    simp only [List.ofFn_succ (f := xs), List.ofFn_succ (f := fun i => List.ofFn (rows i)),
      List.flatten_cons, process, Fin.sum_univ_succ]
    have takeRow (v : Word) : (List.ofFn (rows 0) ++ v).take m = List.ofFn (rows 0) :=
      List.take_left' List.length_ofFn
    have dropRow (v : Word) : (List.ofFn (rows 0) ++ v).drop m = v :=
      List.drop_left' List.length_ofFn
    simp only [takeRow, dropRow]
    split
    · rename_i h
      obtain ⟨hlen,hval⟩ := ih (fun i => xs i.succ) (fun i => rows i.succ)
        (addRow (List.ofFn (rows 0)) acc false) (by rw [length_add]; all_goals simp [ha])
      refine ⟨hlen, ?_⟩
      rw [hval, add_mod List.length_ofFn ha]
      ac_rfl
    · rename_i h
      simpa [h] using ih (fun i => xs i.succ) (fun i => rows i.succ) acc ha

private theorem encode_sum (k : ℕ) (r : Residue k) (bs : Word)
    (hl : bs.length = width k) (hv : (number bs : Residue k) = r) :
    List.ofFn ((residueBits k).symm r) = bs := by
  obtain ⟨x,hx⟩ : ∃ x : Cube (width k), List.ofFn x = bs :=
    ⟨fun i => bs.get (Fin.cast hl.symm i), by
      apply List.ext_getElem (by simpa using hl.symm)
      intro i h _
      simp⟩
  rw [← hx] at hv ⊢
  rw [← residueBits_number] at hv
  rw [← hv, Equiv.symm_apply_apply]

private theorem public_output (k : ℕ) (a : Weights k) (r : Residue k) :
    List.ofFn ((publicBits k).symm (a,r)) =
    List.ofFn ((weightBits k).symm a) ++ List.ofFn ((residueBits k).symm r) := by
  let u := (publicBits k).symm (a,r)
  have h := (publicBits k).apply_symm_apply (a,r)
  have ha := congrArg (fun v => (weightBits k).symm v.1) h
  have hr := congrArg (fun v => (residueBits k).symm v.2) h
  change (weightBits k).symm (weightBits k _) = _ at ha
  change (residueBits k).symm (residueBits k _) = _ at hr
  rw [Equiv.symm_apply_apply] at ha hr
  rw [← ha, ← hr, List.ofFn_add]
  rfl

private theorem row_values (k : ℕ) (raw : Cube (items k * width k)) :
    let rows := fun (i : Fin (items k)) (j : Fin (width k)) =>
      raw (finProdFinEquiv (i,j))
    List.ofFn raw = (List.ofFn fun i => List.ofFn (rows i)).flatten ∧
      ∀ i, weightBits k raw i = (number (List.ofFn (rows i)) : Residue k) := by
  intro rows
  constructor
  · rw [List.ofFn_mul]
    congr 1
    congr 1
    funext i
    congr 1
    funext j
    apply congrArg raw
    apply Fin.ext
    change i.val * width k + j.val = j.val + width k * i.val
    ring
  · intro i
    exact residueBits_number k (rows i)

private theorem fields (w : Word) :
    let k := level w.length
    let ax := (layout w.length w.get).1
    w.take (items k) = List.ofFn ax.2 ∧
    (w.drop (items k)).take (items k * width k) = List.ofFn ((weightBits k).symm ax.1) := by
  intro k ax
  have fit : budget k ≤ w.length :=
    Nat.findGreatest_spec (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget, items,width])
  change items k + items k * width k ≤ w.length at fit
  constructor
  · apply List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl
  · apply List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    change _ = ((weightBits k).symm (weightBits k _) _) 
    rw [Equiv.symm_apply_apply]
    rfl

/-- The exact published word function, including all padding and zero-width
cases, is computed by the selector-controlled bit-serial evaluator. -/
theorem candidate_eq (w : Word) :
    candidate w = List.replicate w.length true ++ false :: payload w := by
  let k := level w.length
  let ax := (layout w.length w.get).1
  let raw := (weightBits k).symm ax.1
  let rows := fun (i : Fin (items k)) (j : Fin (width k)) => raw (finProdFinEquiv (i,j))
  obtain ⟨hsel, hraw⟩ := fields w
  change w.take (items k) = List.ofFn ax.2 at hsel
  change (w.drop (items k)).take (items k * width k) = List.ofFn raw at hraw
  let result := process (width k) (List.ofFn ax.2) (List.ofFn raw) (List.replicate (width k) false)
  obtain ⟨flatten, vals⟩ := row_values k raw
  have spec := process_spec ax.2 rows (List.replicate (width k) false) (by simp)
  change _ = (List.ofFn fun i => List.ofFn (rows i)).flatten at flatten
  rw [← flatten] at spec
  obtain ⟨hlen, hval⟩ := spec
  have vs (i : Fin (items k)) : ax.1 i = (number (List.ofFn (rows i)) : Residue k) := by
    simpa only [raw, Equiv.apply_symm_apply] using vals i
  have hv : (number result : Residue k) = value ax.1 ax.2 := by
    simpa only [value, vs, zero_number, Nat.cast_zero, zero_add] using hval
  change List.replicate w.length true ++ false :: List.ofFn ((publicBits k).symm (ax.1, value ax.1 ax.2)) = _
  rw [public_output, encode_sum k _ result hlen hv]
  unfold payload
  change _ = List.replicate w.length true ++ false ::
    ((w.drop (items k)).take (items k * width k) ++ process (width k) (w.take (items k))
      ((w.drop (items k)).take (items k * width k)) (List.replicate (width k) false))
  rw [hsel, hraw]

end TCS7167BitEvaluator

namespace TCS7167RowMachine
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator

/-- Header is one true bit per accumulator cell, then false. Each row
starts with its selector, followed by (true, digit) pairs and a false stop. -/
inductive PC where
  | header | start | flag (selected carry : Bool) | digit (selected carry : Bool)
  | rewind | flush
  deriving DecidableEq, Fintype

private def ops (input acc tmp : Edit) (i : Fin 3) : Edit :=
  if i = 0 then input else if i = 1 then acc else tmp

private def bank (input acc tmp : Word) (i : Fin 3) : Word :=
  if i = 0 then input else if i = 1 then acc else tmp

def program : Program PC 2 where
  start := .header
  table q top :=
    match q with
    | .header => match top 0 with
      | none => none
      | some true => some (.header, ops .pop (.push false) .keep, none)
      | some false => some (.start, ops .pop .keep .keep, none)
    | .start => match top 0 with
      | none => some (.flush, ops .keep .keep .keep, none)
      | some s => some (.flag s false, ops .pop .keep .keep, none)
    | .flag s c => match top 0 with
      | none => none
      | some false => some (.rewind, ops .pop .keep .keep, none)
      | some true => some (.digit s c, ops .pop .keep .keep, none)
    | .digit s c => match top 0 with
      | none => none
      | some b =>
        let a := (top 1).getD false
        let v := if s then b ^^ a ^^ c else a
        let nextCarry := s && ((b && a) || ((b ^^ a) && c))
        some (.flag s nextCarry, ops .pop .pop (.push v), some b)
    | .rewind => match top 2 with
      | none => some (.start, ops .keep .keep .keep, none)
      | some b => some (.rewind, ops .keep (.push b) .pop, none)
    | .flush => match top 1 with
      | none => none
      | some b => some (.flush, ops .keep .pop .keep, some b)

/-- A polynomial clock on all words, including malformed packets. -/
private def rank : PC → ℕ
  | .rewind => 2
  | .start => 1
  | _ => 0

private def measure (q : PC) (st : Bank 2) :=
  6*(st 0).length + (st 1).length + 2*(st 2).length + rank q

private theorem decrease {q q' : PC} {st : Bank 2} {edits out}
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    measure q' (fun i => (edits i).apply (st i)) < measure q st := by
  cases h0 : st 0 <;> cases h1 : st 1 <;> cases h2 : st 2 <;> cases q <;>
    simp [program, h0, h1, h2] at h <;>
    (repeat' split at h)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals simp [ops, measure, Edit.apply, rank, h0, h1, h2] <;> omega

private theorem run_mono {Q : Type} {t : ℕ} (P : Program Q t) (f g : ℕ)
    (hfg : f ≤ g) (q : Q) (st : Bank t) (rev ans : Word)
    (h : run P f q st rev = some ans) : run P g q st rev = some ans := by
  induction f generalizing g q st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem halts (fuel : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (enough : measure q st < fuel) : ∃ ans, run program fuel q st rev = some ans := by
  induction fuel generalizing q st rev with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    cases he : program.table q (fun i => (st i)[0]?) with
    | none => exact ⟨_,rfl⟩
    | some inst =>
      obtain ⟨next,edits,out⟩ := inst
      exact ih _ _ _ (by have := decrease he; omega)

private def eval (q : PC) (st : Bank 2) (rev : Word) : Word :=
  (run program (measure q st+1) q st rev).getD []

private theorem eval_at (f : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (hf : measure q st < f) : run program f q st rev = some (eval q st rev) := by
  obtain ⟨ans,ha⟩ := halts (measure q st+1) q st rev (by omega)
  simpa [eval,ha] using run_mono program _ f (by omega) _ _ _ _ ha

private theorem eval_step {q q' : PC} {st : Bank 2} {edits out} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    eval q st rev = eval q' (fun i => (edits i).apply (st i)) (out.toList ++ rev) := by
  conv_lhs => unfold eval
  simp only [run, h]
  rw [eval_at _ _ _ _ (decrease h)]
  rfl

private theorem eval_halt {q : PC} {st : Bank 2} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = none) : eval q st rev = rev.reverse := by
  simp [eval, run, h]

def transduce (w : Word) := eval .header (input 2 w) []

theorem transduce_clock (w : Word) : run program (polyBound 6 1 w.length) program.start (input 2 w) [] = some (transduce w) := by
  exact eval_at _ _ _ _ (by simp [measure, rank, program, input, polyBound])

theorem transduce_fp : FP transduce := fp_of_program program 6 1 transduce transduce_clock

private theorem bank_step (q q' : PC) (x a b rev : Word) (u v z : Edit) (o : Option Bool)
    (h : program.table q (fun i => (bank x a b i)[0]?) = some (q',ops u v z,o)) :
    eval q (bank x a b) rev = eval q' (bank (u.apply x) (v.apply a) (z.apply b)) (o.toList ++ rev) := by
  rw [eval_step rev h]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem header_ok (m : ℕ) (tail acc rev : Word) :
    eval .header (bank (List.replicate m true ++ false :: tail) acc []) rev =
    eval .start (bank tail (List.replicate m false ++ acc) []) rev := by
  induction m generalizing acc with
  | zero =>
    exact bank_step .header .start _ _ _ _ .pop .keep .keep none rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    refine (bank_step .header .header _ _ _ _ .pop (.push false) .keep none rfl).trans ?_
    simpa [Edit.apply, List.replicate_succ' (n := m), List.append_assoc] using ih (false::acc)

private theorem rewind_ok (x acc tmp rev : Word) :
    eval .rewind (bank x acc tmp) rev = eval .start (bank x (tmp.reverse ++ acc) []) rev := by
  induction tmp generalizing acc with
  | nil => exact bank_step .rewind .start _ _ _ _ .keep .keep .keep none rfl
  | cons b tmp ih =>
    refine (bank_step .rewind .rewind _ _ _ _ .keep (.push b) .pop none rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::acc)

private theorem flush_ok (acc rev : Word) :
    eval .flush (bank [] acc []) rev = rev.reverse ++ acc := by
  induction acc generalizing rev with
  | nil => simpa using eval_halt (q := .flush) (st := bank [] [] []) rev rfl
  | cons b tail ih =>
    refine (bank_step .flush .flush _ _ _ _ .keep .pop .keep (some b) rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::rev)

private theorem digits_ok (s c : Bool) (row acc rest tmp rev : Word) (hl : row.length = acc.length) :
    eval (.flag s c) (bank (digits row ++ rest) acc tmp) rev =
    eval .start (bank rest (tmp.reverse ++ (if s then addRow row acc c else acc)) [])
      (row.reverse ++ rev) := by
  induction row generalizing c acc tmp rev with
  | nil =>
    cases acc with
    | nil =>
      refine (bank_step (.flag s c) .rewind _ _ _ _ .pop .keep .keep none rfl).trans ?_
      simpa [Edit.apply, digits, addRow] using rewind_ok rest [] tmp rev
    | cons => simp at hl
  | cons b row ih =>
    cases acc with
    | nil => simp at hl
    | cons a acc =>
      let new := if s then b ^^ a ^^ c else a
      let carry := s && ((b && a) || ((b ^^ a) && c))
      refine (bank_step (.flag s c) (.digit s c) _ _ _ _ .pop .keep .keep none rfl).trans ?_
      refine (bank_step (.digit s c) (.flag s carry) _ _ _ _ .pop .pop (.push new) (some b) rfl).trans ?_
      have step := ih carry acc (new::tmp) (b::rev) (by simpa using hl)
      cases s <;> simpa [Edit.apply, digits, new, carry, addRow, List.reverse_cons, List.append_assoc] using step

def foldRows : List (Bool × Word) → Word → Word
  | [], acc => acc
  | (s,row)::xs, acc => foldRows xs (if s then addRow row acc false else acc)

private theorem rows_ok (m : ℕ) (rows : List (Bool × Word)) (acc rev : Word)
    (ha : acc.length = m) (hrows : ∀ p ∈ rows, p.2.length = m) :
    eval .start (bank (packets rows) acc []) rev =
    rev.reverse ++ (rows.map Prod.snd).flatten ++ foldRows rows acc := by
  induction rows generalizing acc rev with
  | nil =>
    refine (bank_step .start .flush _ _ _ _ .keep .keep .keep none rfl).trans ?_
    simpa [Edit.apply, packets, foldRows] using flush_ok acc rev
  | cons pair rows ih =>
    obtain ⟨s,row⟩ := pair
    have hr : row.length = m := hrows _ List.mem_cons_self
    have hl : (if s then addRow row acc false else acc).length = m := by
      split
      · exact (by rw [TCS7167BitEvaluator.length_add row acc false (hr.trans ha.symm), hr])
      · exact ha
    refine (bank_step .start (.flag s false) _ _ _ _ .pop .keep .keep none rfl).trans ?_
    rw [show Edit.pop.apply (packets ((s,row)::rows)) = digits row ++ packets rows by rfl]
    simp only [Edit.apply, Option.toList_none, List.nil_append]
    rw [digits_ok _ _ _ _ _ _ _ (hr.trans ha.symm)]
    simpa [foldRows, List.reverse_append, List.append_assoc] using
      ih _ (row.reverse ++ rev) hl (fun p hp => hrows p (List.mem_cons_of_mem _ hp))

theorem transduce_encode (m : ℕ) (rows : List (Bool × Word))
    (hw : ∀ p ∈ rows, p.2.length = m) :
    transduce (encode m rows) = (rows.map Prod.snd).flatten ++ foldRows rows (List.replicate m false) := by
  have hb (w : Word) : input 2 w = bank w [] [] := by funext i; fin_cases i <;> rfl
  unfold transduce encode
  rw [hb, header_ok]
  simpa using rows_ok m rows (List.replicate m false) [] (by simp) hw

end TCS7167RowMachine

namespace TCS7167Packing
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator TCS7167RowMachine TCS7167PackedSubsetSum

private theorem wellFormed (m : ℕ) (xs data : Word) (h : data.length = xs.length*m) :
    (∀ p ∈ pairRows m xs data, p.2.length = m) ∧
    ((pairRows m xs data).map Prod.snd).flatten = data := by
  induction xs generalizing data with
  | nil => simpa [pairRows] using (List.length_eq_zero_iff.mp (by simpa using h : data.length = 0)).symm
  | cons b xs ih =>
    simp only [List.length_cons,Nat.succ_mul] at h
    have ht : (data.drop m).length = xs.length*m := by simp [h]
    obtain ⟨hw,hf⟩ := ih _ ht
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with he | he
      · subst p; simp [h]
      · exact hw p he
    · simp [pairRows, hf]

private theorem folded (m : ℕ) (xs data acc : Word) :
    foldRows (pairRows m xs data) acc = process m xs data acc := by
  induction xs generalizing data acc with
  | nil => rfl
  | cons b xs ih => simp [pairRows,foldRows,process,ih]

private theorem formatFacts (w : Word) :
    let n := items (level w.length)
    let m := width (level w.length)
    ((w.drop n).take (n*m)).length = (w.take n).length*m := by
  intro n m
  have hf : budget (level w.length) ≤ w.length := Nat.findGreatest_spec
    (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget,items,width])
  change n+n*m ≤ w.length at hf
  simp only [List.length_take, List.length_drop]
  rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]

theorem payload_via_machine (w : Word) : transduce (formatInput w) = payload w := by
  have ⟨hw,hf⟩ := wellFormed _ _ _ (formatFacts w)
  unfold formatInput
  rw [transduce_encode _ _ hw, hf, folded]
  rfl

/-- The exact published evaluator follows from a polynomial-clock stack
implementation of the input formatter alone. -/
theorem candidate_fp_of_format (h : StackFP formatInput) : FP candidate := by
  have hp : FP payload := by
    have hh := fp_after_stack_formatter program formatInput transduce h 6 1 transduce_clock
    simpa only [payload_via_machine] using hh
  have he : candidate = fun w => List.replicate w.length true ++ false :: payload w := funext candidate_eq
  rw [he]
  exact AtlasLengthPrefix.fp_length_prefix _ hp

end TCS7167Packing

namespace TCS7167Packing
open Atlas500.B TCS7167PackedSubsetSum

/-- Unary-register schedule. A zero countdown means that reading one more
input bit will reach the next fitting level. All updates are additions of
old counters and fixed constants, or one decrement. -/
structure Counters where
  wait : ℕ
  gap : ℕ
  first : ℕ
  second : ℕ
  oddStep : ℕ
  count : ℕ
  rowWidth : ℕ
  deriving DecidableEq, Repr

def origin : Counters := ⟨2,2,22,42,1,0,0⟩

def tick (s : Counters) : Counters :=
  if s.wait = 0 then
    ⟨s.gap+s.first, s.gap+s.first, s.first+s.second, s.second+24,
      s.oddStep+2, s.count+s.oddStep, s.rowWidth+s.oddStep+1⟩
  else { s with wait := s.wait-1 }

def scanLength : ℕ → Counters
  | 0 => origin
  | N+1 => tick (scanLength N)

private def invariant (N k : ℕ) : Counters :=
  ⟨budget (k+1) - (N+1), 4*k^3+9*k^2+9*k+2, 12*k^2+30*k+22,
    24*k+42, 2*k+1, items k, width k⟩

private theorem gap_identity (k : ℕ) :
    budget (k+1) = budget k + (4*k^3+9*k^2+9*k+3) := by
  simp [budget,width,items]
  ring

private theorem budget_mono : StrictMono budget :=
  strictMono_nat_of_lt_succ fun k => by rw [gap_identity]; omega

private theorem schedule_invariant (N : ℕ) :
    ∃ k, budget k ≤ N ∧ N < budget (k+1) ∧ scanLength N = invariant N k := by
  induction N with
  | zero => exact ⟨0,by decide,by decide,rfl⟩
  | succ N ih =>
    obtain ⟨k,hl,hh,he⟩ := ih
    rw [scanLength, he]
    by_cases h : N+1 = budget (k+1)
    · refine ⟨k+1, by omega, by rw [h]; exact budget_mono (Nat.lt_succ_self _), ?_⟩
      have hg := gap_identity (k+1)
      have hwait : budget ((k+1)+1) - ((N+1)+1) =
          4*(k+1)^3+9*(k+1)^2+9*(k+1)+2 := by omega
      rw [h] at hwait
      simp only [tick,invariant,hwait,h,Nat.sub_self,if_pos,items,width]
      congr 1 <;> ring
    · refine ⟨k,by omega,by omega,?_⟩
      have hn : budget (k+1) - (N+1) ≠ 0 := by omega
      simp only [tick,invariant,hn]
      congr 1

theorem schedule_at (N : ℕ) : scanLength N = invariant N (level N) := by
  obtain ⟨k,hlo,hhi,hk⟩ := schedule_invariant N
  have hkn : k ≤ N := ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
    (Nat.le_add_right _ _)).trans hlo
  have hkl : k ≤ level N := Nat.le_findGreatest (P := fun i => budget i ≤ N) hkn hlo
  have fits : budget (level N) ≤ N := Nat.findGreatest_spec
    (P := fun j => budget j ≤ N) (Nat.zero_le _) (by simp [budget,width,items])
  have eq : k = level N := by
    by_contra h
    have := budget_mono.monotone (show k+1 ≤ level N by omega)
    omega
  simpa only [← eq] using hk

theorem dimensions (N : ℕ) :
    (scanLength N).count = items (level N) ∧ (scanLength N).rowWidth = width (level N) := by
  rw [schedule_at]; exact ⟨rfl,rfl⟩

/-- Total number of unary counter symbols after reading N bits. The bound
also controls a literal copy-and-add implementation of each update. -/
def storage (s : Counters) :=
  s.wait+s.gap+s.first+s.second+s.oddStep+s.count+s.rowWidth

theorem storage_bound (N : ℕ) : storage (scanLength N) ≤ 100*(N+1) := by
  obtain ⟨k,hlo,hhi,hk⟩ := schedule_invariant N
  have hg := gap_identity k
  rw [hk]
  unfold storage invariant
  simp only
  have hw : budget (k+1)-(N+1) ≤ 4*k^3+9*k^2+9*k+2 := by omega
  have hpoly : 2*(4*k^3+9*k^2+9*k+2)+(12*k^2+30*k+22)+(24*k+42)+
      (2*k+1)+items k+width k ≤ 100*(budget k+1) := by
    cases k with
    | zero => decide
    | succ k => simp only [items,width,budget]; ring_nf; omega
  omega

def formatByScan (w : Word) : Word :=
  let s := scanLength w.length
  TCS7167RowMachine.encode s.rowWidth (pairRows s.rowWidth (w.take s.count)
    ((w.drop s.count).take (s.count*s.rowWidth)))

theorem formatByScan_eq (w : Word) : formatByScan w = formatInput w := by
  simp only [formatByScan,formatInput,(dimensions w.length).1,(dimensions w.length).2]

/-- Six end-of-register transitions, 24 bonus ticks and a bank switch. -/
def crossingCharge (s : Counters) : ℕ :=
  s.gap+s.first+s.second+s.oddStep+s.count+s.rowWidth+31

/-- Extra ticks beyond the single scan transition per input bit. -/
def crossingTicks : ℕ → ℕ
  | 0 => 0
  | N+1 => crossingTicks N + if (scanLength N).wait = 0 then crossingCharge (scanLength N) else 0

private theorem crossing_charge_le (N k : ℕ) :
    crossingCharge (invariant N k) + 34*budget k ≤ 34*budget (k+1) := by
  rw [gap_identity]
  simp only [crossingCharge,invariant,items,width]
  ring_nf
  omega

private theorem amortization (N : ℕ) :
    ∃ k, budget k ≤ N ∧ N < budget (k+1) ∧ crossingTicks N ≤ 34*budget k := by
  induction N with
  | zero => exact ⟨0,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨k,hlo,hhi,hcost⟩ := ih
    obtain ⟨j,hjl,hjh,hs⟩ := schedule_invariant N
    have hjk : j = k := by
      rcases lt_trichotomy j k with h|h|h
      · have := budget_mono.monotone (show j+1 ≤ k by omega); omega
      · exact h
      · have := budget_mono.monotone (show k+1 ≤ j by omega); omega
    subst j
    rw [crossingTicks,hs]
    by_cases h : N+1 = budget (k+1)
    · refine ⟨k+1,by omega,by rw [h]; exact budget_mono (Nat.lt_succ_self _),?_⟩
      have hz : (invariant N k).wait = 0 := by simp [invariant,h]
      rw [if_pos hz]
      have := crossing_charge_le N k
      omega
    · refine ⟨k,by omega,by omega,?_⟩
      have hn : (invariant N k).wait ≠ 0 := by simp only [invariant]; omega
      simpa [hn] using hcost

/-- Fuel allocated to the controller phases, including the final halt inspection. -/
def formatterFuel (N : ℕ) : ℕ :=
  let n := items (level N)
  let m := width (level N)
  43 + N + crossingTicks N + 1 + N + 1 + m + 1 + n + 1 + n + 1 + n*(2*m+2) + 1

theorem formatterFuel_le (N : ℕ) : formatterFuel N ≤ polyBound 50 1 N := by
  obtain ⟨j,hjl,_,hj⟩ := amortization N
  have hcost : crossingTicks N ≤ 34*N := by omega
  have hf : budget (level N) ≤ N := Nat.findGreatest_spec
    (P := fun j => budget j ≤ N) (Nat.zero_le _) (by simp [budget,items,width])
  let k := level N
  let n := items k
  let m := width k
  change n+n*m ≤ N at hf
  have hm : m ≤ N := by
    by_cases h : k = 0
    · simp [m,width,h,items]
    · have hp : 0 < n := by simpa [n,items] using (Nat.pow_pos (Nat.pos_of_ne_zero h) (n := 2))
      have := Nat.mul_le_mul_right m hp
      omega
  change 43+N+crossingTicks N+1+N+1+m+1+n+1+n+1+n*(2*m+2)+1 ≤ 50*(N+1)^1
  have he : n*(2*m+2) = 2*(n*m)+2*n := by ring
  rw [he,pow_one]; omega

end TCS7167Packing

namespace TCS7167Formatter
open Atlas500.B AtlasBitStacks TCS7167Packing

inductive Field where
  | gap | first | second | oddStep | count | rowWidth
  deriving DecidableEq, Repr

instance : Fintype Field where
  elems := {.gap, .first, .second, .oddStep, .count, .rowWidth}
  complete f := by cases f <;> decide

inductive Reg where
  | raw | saved | backwards | selectors | wait
  | counter (side : Bool) (field : Field)
  deriving Fintype, DecidableEq, Repr

inductive Control where
  | init (index : Fin 43)
  | scan (side : Bool)
  | drain (side : Bool) (field : Field)
  | bonus (side : Bool) (index : Fin 25)
  | restore (side : Bool)
  | header (side : Bool)
  | takeSelectors (side : Bool)
  | restoreSelectors (side : Bool)
  | row (side : Bool)
  | coordinate (side : Bool)
  | literal (side : Bool)
  deriving Fintype, DecidableEq, Repr

def initialCount : Reg → ℕ
  | .wait | .counter false .gap => 2
  | .counter false .first => 22
  | .counter false .second => 42
  | .counter false .oddStep => 1
  | _ => 0

def successor : Field → Option Field
  | .gap => some .first
  | .first => some .second
  | .second => some .oddStep
  | .oddStep => some .count
  | .count => some .rowWidth
  | .rowWidth => none

/-- Transfer one unary unit of the source field to every destination
containing that summand in the next-level recurrence. -/
def contributes : Field → Field → Bool
  | .gap, .gap | .first, .gap | .first, .first | .second, .first
  | .second, .second | .oddStep, .oddStep | .oddStep, .count
  | .oddStep, .rowWidth | .count, .count | .rowWidth, .rowWidth => true
  | _, _ => false

def drainEdit (side : Bool) (src : Field) : Reg → Edit
  | .wait => if src = .gap ∨ src = .first then .push true else .keep
  | .counter bank dst =>
    if bank = side then (if src = dst then .pop else .keep)
    else if contributes src dst then .push true else .keep
  | _ => .keep

def bonusCount : Field → ℕ
  | .second => 24
  | .oddStep => 2
  | .rowWidth => 1
  | _ => 0

def moveBit (src dst : Reg) (b : Bool) (i : Reg) : Edit :=
  if i = src then .pop else if i = dst then .push b else .keep

abbrev Step := Control × (Reg → Edit) × Option Bool

/-- Explicit finite controller. The two counter banks alternate between
levels. A crossing consumes each old bank and builds its successor in
the empty bank. The formatter then reuses the width counters to delimit rows. -/
def table (pc : Control) (top : Reg → Option Bool) : Option Step :=
  let stay := fun _ : Reg => Edit.keep
  match pc with
  | .init j =>
    if j.val = 42 then some (.scan false, stay, none)
    else some (.init (j+1), fun i => if j.val < initialCount i then .push true else .keep, none)
  | .scan s =>
    match top .raw with
    | none => some (.restore s, stay, none)
    | some b =>
      let crossing := (top .wait).isNone
      some (if crossing then .drain s .gap else .scan s,
        fun i => if i = .wait then .pop else moveBit .raw .saved b i, none)
  | .drain s f =>
    if (top (.counter s f)).isSome then some (.drain s f,drainEdit s f,none)
    else some (match successor f with | some g => .drain s g | none => .bonus s 0, stay,none)
  | .bonus s j =>
    if j.val = 24 then some (.scan (!s),stay,none)
    else some (.bonus s (j+1), fun i => match i with
      | .counter b f => if b != s && j.val < bonusCount f then .push true else .keep
      | _ => .keep, none)
  | .restore s =>
    match top .saved with
    | some b => some (.restore s,moveBit .saved .raw b,none)
    | none => some (.header s,stay,none)
  | .header s =>
    if (top (.counter s .rowWidth)).isSome then
      some (.header s,moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true, some true)
    else some (.takeSelectors s,stay,some false)
  | .takeSelectors s =>
    if (top (.counter s .count)).isSome then
      some (.takeSelectors s,fun i => if i = .counter s .count then .pop
        else moveBit .raw .backwards ((top .raw).getD false) i,none)
    else some (.restoreSelectors s,stay,none)
  | .restoreSelectors s =>
    match top .backwards with
    | some b => some (.restoreSelectors s,moveBit .backwards .selectors b,none)
    | none => some (.row (!s),stay,none)
  | .row s =>
    match top .selectors with
    | none => none
    | some b => some (.coordinate s,fun i => if i = .selectors then .pop else .keep,some b)
  | .coordinate s =>
    if (top (.counter s .rowWidth)).isSome then
      some (.literal s,moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true,some true)
    else some (.row (!s),stay,some false)
  | .literal s =>
    some (.coordinate s,fun i => if i = .raw then .pop else .keep, some ((top .raw).getD false))

/-- Use an equivalence taking the distinguished input or start element to
index zero. The transition table itself uses only named finite controls. -/
noncomputable def numbering {α : Type} [Fintype α] (start : α) :
    α ≃ Fin (Fintype.card α-1+1) := by
  classical
  haveI : Nonempty α := ⟨start⟩
  let e : α ≃ Fin (Fintype.card α-1+1) := (Fintype.equivFin α).trans
    (finCongr (by have := Fintype.card_pos (α := α); omega))
  exact e.trans (Equiv.swap (e start) 0)

def namedRun : ℕ → Control → (Reg → Word) → Word → Option Word
  | 0, _, _, _ => none
  | fuel+1, pc, bank, rev =>
    match table pc (fun r => (bank r)[0]?) with
    | none => some rev.reverse
    | some (pc',edits,out) =>
      namedRun fuel pc' (fun r => (edits r).apply (bank r)) (out.toList ++ rev)

noncomputable def program :
    Program (Fin (Fintype.card Control-1+1)) (Fintype.card Reg-1) where
  start := numbering (Control.init 0) (.init 0)
  table q read :=
    let regs := numbering Reg.raw
    (table ((numbering (Control.init 0)).symm q) (fun r => read (regs r))).map
      (fun (q',e,out) => (numbering (Control.init 0) q', fun i => e (regs.symm i), out))

theorem numbered_run (t : ℕ) (pc : Control) (bank : Reg → Word) (rev : Word) :
    run program t (numbering (Control.init 0) pc) (fun i => bank ((numbering Reg.raw).symm i)) rev =
      namedRun t pc bank rev := by
  induction t generalizing pc bank rev with
  | zero => rfl
  | succ t ih =>
    simp only [run, namedRun, program, Equiv.symm_apply_apply]
    cases he : table pc (fun r => (bank r)[0]?) with
    | none => rfl
    | some inst =>
      obtain ⟨next,e,o⟩ := inst
      exact ih next (fun r => (e r).apply (bank r)) _

theorem run_initial (fuel : ℕ) (w : Word) :
    run program fuel program.start (input _ w) [] =
      namedRun fuel (.init 0) (fun r => if r = .raw then w else []) [] := by
  have h0 : numbering Reg.raw .raw = 0 := by simp [numbering]
  have hb : input (Fintype.card Reg-1) w = fun i =>
      if (numbering Reg.raw).symm i = Reg.raw then w else [] := by
    funext i
    have hiff : (numbering Reg.raw).symm i = Reg.raw ↔ i = 0 := by
      rw [Equiv.symm_apply_eq,h0]
    simp [input,hiff]
  rw [hb]
  exact numbered_run _ (.init 0) (fun r => if r = .raw then w else []) []

/-- The remaining certificate for this particular controller can be stated
directly in its named semantics. Renumbering the finite bank is verified. -/
theorem formatter_of_clock (B k : ℕ)
    (h : ∀ w, namedRun (polyBound B k w.length) (.init 0)
      (fun r => if r = .raw then w else []) [] = some (formatInput w)) :
    StackFP formatInput := by
  refine ⟨_,_,B,k,program,fun w => ?_⟩
  exact (run_initial _ w).trans (h w)

private theorem namedRun_mono (small large : ℕ) (hle : small ≤ large)
    (q : Control) (v : Reg → Word) (rev result : Word)
    (h : namedRun small q v rev = some result) : namedRun large q v rev = some result := by
  induction small generalizing large q v rev with
  | zero => simp [namedRun] at h
  | succ small ih =>
    obtain ⟨large,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show large ≠ 0 by omega)
    simp only [namedRun] at h ⊢
    split at h
    · exact h
    · exact ih large (by omega) _ _ _ h

theorem formatter_of_exact_execution
    (h : ∀ w, namedRun (formatterFuel w.length) (.init 0)
      (fun r => if r = .raw then w else []) [] = some (formatInput w)) :
    StackFP formatInput := by
  apply formatter_of_clock 50 1
  intro w
  exact namedRun_mono _ _ (formatterFuel_le w.length) _ _ _ _ (h w)

end TCS7167Formatter

set_option linter.unusedSimpArgs false

namespace TCS7167Formatter
open Atlas500.B AtlasBitStacks TCS7167Packing TCS7167PackedSubsetSum

abbrev Cfg := Control × (Reg → Word) × Word

def Leads (c c' : Cfg) (t : ℕ) : Prop :=
  ∀ f, namedRun (t+f) c.1 c.2.1 c.2.2 = namedRun f c'.1 c'.2.1 c'.2.2

theorem Leads.refl (c : Cfg) : Leads c c 0 := fun f => by simp

theorem Leads.trans {a b c : Cfg} {t t' : ℕ} (h : Leads a b t) (h' : Leads b c t') :
    Leads a c (t+t') := fun f => by rw [Nat.add_assoc, h, h']

theorem Leads.step {pc pc' : Control} {B B' : Reg → Word} {rev rev' : Word}
    {e : Reg → Edit} {o : Option Bool}
    (h : table pc (fun r => (B r)[0]?) = some (pc',e,o))
    (hB : (fun r => (e r).apply (B r)) = B') (hr : o.toList ++ rev = rev') :
    Leads (pc,B,rev) (pc',B',rev') 1 := by
  intro f
  rw [Nat.add_comm]
  simp only [namedRun, h, hB, hr]

theorem run_halt {pc : Control} {B : Reg → Word} {rev : Word}
    (h : table pc (fun r => (B r)[0]?) = none) (f : ℕ) :
    namedRun (f+1) pc B rev = some rev.reverse := by
  simp only [namedRun, h]

theorem run_mono {f : ℕ} {pc : Control} {B : Reg → Word} {rev o : Word}
    (h : namedRun f pc B rev = some o) (g : ℕ) : namedRun (f+g) pc B rev = some o := by
  induction f generalizing pc B rev with
  | zero => simp [namedRun] at h
  | succ f ih =>
    rw [Nat.add_right_comm]
    simp only [namedRun] at h ⊢
    cases he : table pc (fun r => (B r)[0]?) with
    | none => rw [he] at h; exact h
    | some x => obtain ⟨a,b,c⟩ := x; rw [he] at h; exact ih h

def mk (raw saved bw sel : Word) (wt : ℕ) (cnt : Bool → Field → ℕ) : Reg → Word
  | .raw => raw
  | .saved => saved
  | .backwards => bw
  | .selectors => sel
  | .wait => List.replicate wt true
  | .counter b f => List.replicate (cnt b f) true


def get : Field → Counters → ℕ
  | .gap, c => c.gap
  | .first, c => c.first
  | .second, c => c.second
  | .oddStep, c => c.oddStep
  | .count, c => c.count
  | .rowWidth, c => c.rowWidth

def cntOf (s : Bool) (c : Counters) : Bool → Field → ℕ := fun b f => if b = s then get f c else 0

def side : ℕ → Bool
  | 0 => false
  | i+1 => if (scanLength i).wait = 0 then !side i else side i

def scanCfg (w : Word) (i : ℕ) : Cfg :=
  (.scan (side i), mk (w.drop i) (w.take i).reverse [] [] (scanLength i).wait
    (cntOf (side i) (scanLength i)), [])

def initBank (w : Word) (j : ℕ) : Reg → Word :=
  fun r => if r = .raw then w else List.replicate (min j (initialCount r)) true

theorem init_loop (w : Word) : ∀ j (hj : j ≤ 42),
    Leads (.init 0, initBank w 0, []) (.init ⟨j, by omega⟩, initBank w j, []) j := by
  intro j
  induction j with
  | zero => intro _; exact Leads.refl _
  | succ j ih =>
    intro hj
    refine (ih (by omega)).trans (Leads.step (pc' := .init ⟨j+1, by omega⟩) (o := none) (e := fun i => if j < initialCount i then .push true else .keep) ?_ ?_ rfl)
    · have h1 : ((⟨j, by omega⟩ : Fin 43) + 1) = ⟨j+1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add]; omega)
      have h2 : j ≠ 42 := by omega
      simp [table, h1, h2]
    · funext r
      by_cases hr : r = .raw
      · subst hr; simp [initBank, initialCount, Edit.apply]
      · simp only [initBank, hr, if_false]
        split_ifs with hc
        · rw [show min (j+1) (initialCount r) = min j (initialCount r) + 1 by omega,
            List.replicate_succ]; rfl
        · rw [show min (j+1) (initialCount r) = min j (initialCount r) by omega]; rfl

theorem init_phase (w : Word) : Leads (.init 0, fun r => if r = .raw then w else [], [])
    (scanCfg w 0) 43 := by
  have h0 : (fun r : Reg => if r = .raw then w else []) = initBank w 0 := by
    funext r; simp [initBank]
  rw [h0]
  show Leads _ (Control.scan false, _, []) (42+1)
  refine (init_loop w 42 le_rfl).trans (Leads.step (pc' := .scan false) (o := none) (e := fun _ => .keep) ?_ ?_ rfl)
  · simp [table]
  · funext r
    cases r with
    | counter b f => cases b <;> cases f <;> simp [initBank, initialCount, Edit.apply, scanCfg, mk, cntOf, get, side, scanLength, origin]
    | _ => simp [initBank, initialCount, Edit.apply, scanCfg, mk, cntOf, get, side, scanLength, origin]

theorem mk_congr {R S Bw Sel : Word} {W W' : ℕ} {c c' : Bool → Field → ℕ}
    (hW : W = W') (hc : ∀ b g, c b g = c' b g) : mk R S Bw Sel W c = mk R S Bw Sel W' c' := by
  subst hW; have : c = c' := funext fun b => funext fun g => hc b g
  subst this; rfl

def nextPc (s : Bool) (f : Field) : Control :=
  match successor f with
  | some g => .drain s g
  | none => .bonus s 0

def drainRes (s : Bool) (f : Field) (a : ℕ) (cnt : Bool → Field → ℕ) : Bool → Field → ℕ :=
  fun b g => if b = s then (if g = f then 0 else cnt b g)
    else cnt b g + if contributes f g then a else 0

def waitAdd (f : Field) (a : ℕ) : ℕ := if f = .gap ∨ f = .first then a else 0

theorem drain_field (s : Bool) (f : Field) (R S Bw Sel rev : Word) : ∀ a W cnt, cnt s f = a →
    Leads (.drain s f, mk R S Bw Sel W cnt, rev)
      (nextPc s f, mk R S Bw Sel (W + waitAdd f a) (drainRes s f a cnt), rev) (a+1) := by
  intro a
  induction a with
  | zero =>
    intro W cnt ha
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · cases f <;> simp [table, mk, ha, successor, nextPc]
    · show mk R S Bw Sel W cnt = _
      apply mk_congr (by simp [waitAdd])
      intro b g; simp only [drainRes]
      split_ifs <;> simp_all
  | succ a ih =>
    intro W cnt ha
    let cnt1 : Bool → Field → ℕ := fun b g => if b = s then (if g = f then a else cnt b g)
      else cnt b g + if contributes f g then 1 else 0
    have h1 := ih (W + if f = .gap ∨ f = .first then 1 else 0) cnt1 (by simp [cnt1])
    rw [show a+1+1 = 1 + (a+1) by omega]
    refine (Leads.step (pc' := .drain s f) (o := none) (e := drainEdit s f)
      (B' := mk R S Bw Sel (W + if f = .gap ∨ f = .first then 1 else 0) cnt1) ?_ ?_ rfl).trans
      ?_
    · simp [table, mk, ha]
    · funext r
      cases r with
      | counter b g =>
        simp only [mk, drainEdit, cnt1]
        by_cases hb : b = s
        · subst hb; by_cases hg : f = g
          · subst hg; simp [Edit.apply, ha]
          · simp [Edit.apply, hg, Ne.symm hg]
        · by_cases hc : contributes f g <;> simp [Edit.apply, hb, hc, List.replicate_succ]
      | wait =>
        simp only [mk, drainEdit]
        by_cases hf : f = .gap ∨ f = .first
        · simp [hf, Edit.apply, List.replicate_succ]
        · simp [hf, Edit.apply]
      | _ => simp [mk, drainEdit, Edit.apply]
    · have e : mk R S Bw Sel (W + waitAdd f (a+1)) (drainRes s f (a+1) cnt) =
          mk R S Bw Sel ((W + if f = .gap ∨ f = .first then 1 else 0) + waitAdd f a)
            (drainRes s f a cnt1) := by
        apply mk_congr
        · simp only [waitAdd]; split_ifs <;> omega
        · intro b g; simp only [drainRes, cnt1]
          split_ifs <;> (try simp_all) <;> omega
      rw [e]; exact h1

theorem bonus_loop (s : Bool) (R S Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    ∀ j (hj : j ≤ 24), Leads (.bonus s 0, mk R S Bw Sel W cnt, rev)
      (.bonus s ⟨j, by omega⟩, mk R S Bw Sel W
        (fun b f => cnt b f + if b ≠ s then min j (bonusCount f) else 0), rev) j := by
  intro j
  induction j with
  | zero =>
    intro _
    have : (fun b f => cnt b f + if b ≠ s then min 0 (bonusCount f) else 0) = cnt := by
      funext b f; simp
    rw [this]; exact Leads.refl _
  | succ j ih =>
    intro hj
    have h1 : ((⟨j, by omega⟩ : Fin 25) + 1) = ⟨j+1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_add]; omega)
    have h2 : j ≠ 24 := by omega
    refine (ih (by omega)).trans (Leads.step (pc' := .bonus s ⟨j+1, by omega⟩) (o := none)
      (e := fun i => match i with
        | .counter b f => if b != s && j < bonusCount f then .push true else .keep
        | _ => .keep) ?_ ?_ rfl)
    · simp [table, h1, h2]
      try (funext i; cases i <;> simp)
    · funext r
      cases r with
      | counter b g =>
        simp only [mk]
        by_cases hb : b = s
        · subst hb; simp [Edit.apply]
        · by_cases hc : j < bonusCount g
          · simp [Edit.apply, hb, hc]
            rw [show cnt b g + (j+1) = (cnt b g + min j (bonusCount g)) + 1 by omega,
              List.replicate_succ]
          · simp [Edit.apply, hb, hc]
            omega
      | _ => simp [mk, Edit.apply]

theorem bonus_phase (s : Bool) (R S Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    Leads (.bonus s 0, mk R S Bw Sel W cnt, rev)
      (.scan (!s), mk R S Bw Sel W
        (fun b f => cnt b f + if b ≠ s then bonusCount f else 0), rev) 25 := by
  refine (bonus_loop s R S Bw Sel rev W cnt 24 le_rfl).trans
    (Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl)
  · simp [table]
  · show mk _ _ _ _ _ _ = _
    apply mk_congr rfl
    intro b g
    have : bonusCount g ≤ 24 := by cases g <;> simp [bonusCount]
    simp [Nat.min_eq_right this]

theorem Leads.congr_right {a b b' : Cfg} {t : ℕ} (h : Leads a b t) (e : b = b') : Leads a b' t :=
  e ▸ h

theorem drop_cons (w : Word) (i : ℕ) (hi : i < w.length) : w.drop i = w[i] :: w.drop (i+1) :=
  List.drop_eq_getElem_cons hi

theorem take_succ_rev (w : Word) (i : ℕ) (hi : i < w.length) :
    (w.take (i+1)).reverse = w[i] :: (w.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp

theorem scan_cross_exact (w : Word) (i : ℕ) (hi : i < w.length) (hz : (scanLength i).wait = 0) :
    Leads (scanCfg w i) (scanCfg w (i+1)) (1 + crossingCharge (scanLength i)) := by
  obtain ⟨c, hcdef⟩ : ∃ c, scanLength i = c := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, side i = s := ⟨_, rfl⟩
  rw [hcdef] at hz ⊢
  have hside : side (i+1) = !s := by simp [side, hcdef, hz, hsdef]
  have htick : scanLength (i+1) = tick c := by simp [scanLength, hcdef]
  have hsc : scanCfg w (i+1) = (.scan (!s), mk (w.drop (i+1)) (w.take (i+1)).reverse [] []
      (tick c).wait (cntOf (!s) (tick c)), []) := by
    simp only [scanCfg, hside, htick]
  have hstep : Leads (scanCfg w i) (.drain s .gap,
      mk (w.drop (i+1)) (w.take (i+1)).reverse [] [] 0 (cntOf s c), []) 1 := by
    simp only [scanCfg, hcdef, hsdef]
    rw [drop_cons w i hi, take_succ_rev w i hi]
    refine Leads.step (o := none)
      (e := fun r => if r = .wait then .pop else moveBit .raw .saved w[i] r) ?_ ?_ rfl
    · simp only [table, mk, hz]; simp [List.getElem?_eq_getElem hi]
    · funext r
      cases r <;> simp [mk, moveBit, Edit.apply, hz]
  rw [hsc]
  clear hsc
  generalize w.drop (i+1) = R at hstep ⊢
  generalize (w.take (i+1)).reverse = S at hstep ⊢
  have h := ((((((hstep.trans (drain_field s .gap R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .first R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .second R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .oddStep R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .count R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .rowWidth R S [] [] [] _ _ _ rfl)).trans (bonus_phase s R S [] [] [] _ _)
  convert h.congr_right (b' := (.scan (!s), mk R S [] [] (tick c).wait (cntOf (!s) (tick c)), [])) ?_ using 1
  · cases s <;> simp [drainRes, cntOf, get, crossingCharge] <;> omega
  · congr 2
    apply mk_congr
    · cases s <;> simp [waitAdd, tick, hz, drainRes, cntOf, get]
    · intro b g
      cases s <;> cases b <;> cases g <;>
        simp [drainRes, cntOf, get, tick, hz, contributes, bonusCount] <;> omega

theorem scan_plain (w : Word) (i : ℕ) (hi : i < w.length) (a : ℕ)
    (hz : (scanLength i).wait = a+1) : Leads (scanCfg w i) (scanCfg w (i+1)) 1 := by
  obtain ⟨c, hcdef⟩ : ∃ c, scanLength i = c := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, side i = s := ⟨_, rfl⟩
  rw [hcdef] at hz
  have hside : side (i+1) = s := by simp [side, hcdef, hz, hsdef]
  have htick : scanLength (i+1) = { c with wait := a } := by
    simp [scanLength, hcdef, tick, hz]
  simp only [scanCfg, hcdef, hsdef, hside, htick]
  rw [drop_cons w i hi, take_succ_rev w i hi]
  refine Leads.step (o := none)
    (e := fun r => if r = .wait then .pop else moveBit .raw .saved w[i] r) ?_ ?_ rfl
  · simp only [table, mk, hz]; simp [List.getElem?_eq_getElem hi]
  · funext r
    cases r with
    | counter b g => cases g <;> simp [mk, moveBit, Edit.apply, cntOf, get]
    | _ => simp [mk, moveBit, Edit.apply, hz]

theorem scan_cross (w : Word) (i : ℕ) (hi : i < w.length) (hz : (scanLength i).wait = 0) :
    ∃ t ≤ storage (scanLength i) + 32, Leads (scanCfg w i) (scanCfg w (i+1)) t := by
  exact ⟨_, by simp only [crossingCharge,storage]; omega, scan_cross_exact w i hi hz⟩

theorem scan_phase_exact (w : Word) : ∀ i ≤ w.length,
    Leads (scanCfg w 0) (scanCfg w i) (i + crossingTicks i) := by
  intro i
  induction i with
  | zero => intro _; exact Leads.refl _
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    rcases hz : (scanLength i).wait with _ | a
    · convert h.trans (scan_cross_exact w i (by omega) hz) using 1 <;>
        simp only [crossingTicks, hz, if_true] <;> omega
    · convert h.trans (scan_plain w i (by omega) a hz) using 1 <;>
        simp only [crossingTicks, hz, Nat.succ_ne_zero, if_false] <;> omega

theorem scan_phase (w : Word) : ∀ i ≤ w.length,
    ∃ t ≤ i * (100*(w.length+1)+32), Leads (scanCfg w 0) (scanCfg w i) t := by
  intro i
  induction i with
  | zero => intro _; exact ⟨0, Nat.zero_le _, Leads.refl _⟩
  | succ i ih =>
    intro hi
    obtain ⟨t, ht, h⟩ := ih (by omega)
    have hsb := storage_bound i
    rcases hz : (scanLength i).wait with _ | a
    · obtain ⟨t', ht', h'⟩ := scan_cross w i (by omega) hz
      refine ⟨t+t', ?_, h.trans h'⟩
      have : storage (scanLength i) + 32 ≤ 100*(w.length+1)+32 := by omega
      rw [Nat.add_mul]; omega
    · exact ⟨t+1, by rw [Nat.add_mul]; omega, h.trans (scan_plain w i (by omega) a hz)⟩

theorem restore_loop (s : Bool) (Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    ∀ L R : Word, Leads (.restore s, mk R L Bw Sel W cnt, rev)
      (.restore s, mk (L.reverse ++ R) [] Bw Sel W cnt, rev) L.length := by
  intro L
  induction L with
  | nil => intro R; exact Leads.refl _
  | cons x L ih =>
    intro R
    rw [List.length_cons, Nat.add_comm]
    refine (Leads.step (pc' := .restore s) (o := none) (e := moveBit .saved .raw x)
      (B' := mk (x::R) L Bw Sel W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::R)

theorem restore_done (s : Bool) (R Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    Leads (.restore s, mk R [] Bw Sel W cnt, rev) (.header s, mk R [] Bw Sel W cnt, rev) 1 :=
  Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl

def mvW (s : Bool) (a : ℕ) (cnt : Bool → Field → ℕ) : Bool → Field → ℕ :=
  fun b g => if g = .rowWidth then (if b = s then cnt b g - a else cnt b g + a) else cnt b g

theorem mvW_step (s : Bool) (a : ℕ) (cnt : Bool → Field → ℕ) (ha : cnt s .rowWidth = a+1) :
    mvW s (a+1) cnt = mvW s a (mvW s 1 cnt) := by
  funext b g; simp only [mvW]; split_ifs <;> simp_all <;> omega

theorem moveW_bank (s : Bool) (R S Bw Sel : Word) (W : ℕ) (cnt : Bool → Field → ℕ) (a : ℕ)
    (ha : cnt s .rowWidth = a+1) :
    (fun r => (moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true r).apply
      (mk R S Bw Sel W cnt r)) = mk R S Bw Sel W (mvW s 1 cnt) := by
  funext r
  cases r with
  | counter b g =>
    cases b <;> cases g <;> cases s <;> simp_all [mk, moveBit, Edit.apply, mvW, List.replicate_succ]
  | _ => simp [mk, moveBit, Edit.apply]

theorem header_loop (s : Bool) (R S Bw Sel : Word) (W : ℕ) : ∀ a cnt rev, cnt s .rowWidth = a →
    Leads (.header s, mk R S Bw Sel W cnt, rev)
      (.takeSelectors s, mk R S Bw Sel W (mvW s a cnt), false :: (List.replicate a true ++ rev))
      (a+1) := by
  intro a
  induction a with
  | zero =>
    intro cnt rev ha
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ = _
      apply mk_congr rfl; intro b g; simp [mvW]
  | succ a ih =>
    intro cnt rev ha
    rw [show a+1+1 = 1+(a+1) by omega, mvW_step s a cnt ha]
    refine (Leads.step (pc' := .header s) (o := some true)
      (e := moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true) ?_
      (moveW_bank s R S Bw Sel W cnt a ha) rfl).trans ?_
    · simp [table, mk, ha]
    · have := ih (mvW s 1 cnt) (true :: rev) (by simp [mvW, ha])
      simpa [List.replicate_succ'] using this

theorem take_loop (s : Bool) (S Sel rev : Word) (W : ℕ) : ∀ a L Bw cnt, cnt s .count = a →
    a ≤ L.length →
    Leads (.takeSelectors s, mk L S Bw Sel W cnt, rev)
      (.restoreSelectors s, mk (L.drop a) S ((L.take a).reverse ++ Bw) Sel W
        (fun b g => if b = s ∧ g = .count then 0 else cnt b g), rev) (a+1) := by
  intro a
  induction a with
  | zero =>
    intro L Bw cnt ha _
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ = _
      apply mk_congr rfl; intro b g; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact ha
      · rfl
  | succ a ih =>
    intro L Bw cnt ha hL
    obtain ⟨x, L, rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hL
      | cons x L => exact ⟨x, L, rfl⟩
    let cnt1 : Bool → Field → ℕ := fun b g => if b = s ∧ g = .count then a else cnt b g
    rw [show a+1+1 = 1+(a+1) by omega]
    refine (Leads.step (pc' := .takeSelectors s) (o := none)
      (e := fun i => if i = .counter s .count then .pop else moveBit .raw .backwards x i)
      (B' := mk L S (x::Bw) Sel W cnt1) ?_ ?_ rfl).trans ?_
    · simp [table, mk, ha]
    · funext r
      cases r with
      | counter b g =>
        by_cases h : b = s ∧ g = .count
        · obtain ⟨rfl, rfl⟩ := h; simp [mk, Edit.apply, ha, cnt1]
        · have h' : Reg.counter b g ≠ Reg.counter s .count := by
            intro e; injection e with e1 e2; exact h ⟨e1, e2⟩
          simp [mk, Edit.apply, moveBit, cnt1, h, h']
      | _ => simp [mk, Edit.apply, moveBit]
    · have := ih L (x::Bw) cnt1 (by simp [cnt1]) (by simp at hL; omega)
      convert this using 4
      all_goals first
        | simp
        | (funext b g; simp only [cnt1]; split_ifs <;> rfl)

theorem restoreSel_loop (s : Bool) (R S rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    ∀ Bw Sel : Word, Leads (.restoreSelectors s, mk R S Bw Sel W cnt, rev)
      (.row (!s), mk R S [] (Bw.reverse ++ Sel) W cnt, rev) (Bw.length + 1) := by
  intro Bw
  induction Bw with
  | nil => intro Sel; exact Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  | cons x Bw ih =>
    intro Sel
    rw [List.length_cons, show Bw.length + 1 + 1 = 1 + (Bw.length + 1) by omega]
    refine (Leads.step (pc' := .restoreSelectors s) (o := none) (e := moveBit .backwards .selectors x)
      (B' := mk R S Bw (x::Sel) W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::Sel)

open TCS7167RowMachine in
theorem coord_loop (s : Bool) (S Bw Sel : Word) (W : ℕ) : ∀ a R cnt rev,
    cnt s .rowWidth = a → a ≤ R.length →
    Leads (.coordinate s, mk R S Bw Sel W cnt, rev)
      (.row (!s), mk (R.drop a) S Bw Sel W (mvW s a cnt), (digits (R.take a)).reverse ++ rev)
      (2*a+1) := by
  intro a
  induction a with
  | zero =>
    intro R cnt rev ha _
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ (by simp [digits])
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ = _
      apply mk_congr rfl; intro b g; simp [mvW]
  | succ a ih =>
    intro R cnt rev ha hR
    obtain ⟨x, R, rfl⟩ : ∃ x R', R = x :: R' := by
      cases R with
      | nil => simp at hR
      | cons x R => exact ⟨x, R, rfl⟩
    rw [show 2*(a+1)+1 = 1 + (1 + (2*a+1)) by omega, mvW_step s a cnt ha]
    refine (Leads.step (pc' := .literal s) (o := some true)
      (e := moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true) ?_
      (moveW_bank s (x::R) S Bw Sel W cnt a ha) rfl).trans
      ((Leads.step (pc' := .coordinate s) (o := some x)
      (e := fun i => if i = .raw then .pop else .keep)
      (B' := mk R S Bw Sel W (mvW s 1 cnt)) ?_ ?_ rfl).trans ?_)
    · simp [table, mk, ha]
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, Edit.apply]
    · have := ih R (mvW s 1 cnt) (x :: true :: rev) (by simp [mvW, ha]) (by simp at hR; omega)
      simpa [digits] using this

open TCS7167RowMachine in
theorem rows_loop (m : ℕ) (S Bw : Word) (W : ℕ) : ∀ (Sel : Word) s R cnt rev,
    cnt s .rowWidth = m → cnt (!s) .rowWidth = 0 → Sel.length * m ≤ R.length →
    ∃ s' R' cnt', Leads (.row s, mk R S Bw Sel W cnt, rev)
      (.row s', mk R' S Bw [] W cnt', (packets (pairRows m Sel R)).reverse ++ rev)
      (Sel.length * (2*m+2)) := by
  intro Sel
  induction Sel with
  | nil => intro s R cnt rev _ _ _; exact ⟨s, R, cnt, by simpa [pairRows, packets] using Leads.refl _⟩
  | cons x Sel ih =>
    intro s R cnt rev h1 h2 hR
    have hm : m ≤ R.length := by simp at hR; nlinarith
    have hc := (Leads.step (pc := .row s) (pc' := .coordinate s) (o := some x)
      (e := fun i => if i = .selectors then .pop else .keep)
      (B := mk R S Bw (x::Sel) W cnt) (B' := mk R S Bw Sel W cnt) (rev := rev)
      (by simp [table, mk]) (by funext r; cases r <;> simp [mk, Edit.apply]) rfl).trans
      (coord_loop s S Bw Sel W m R cnt _ h1 hm)
    obtain ⟨s', R', cnt', h⟩ := ih (!s) (R.drop m) (mvW s m cnt) _
      (by simp [mvW, h2]) (by simp [mvW, h1]) (by simp at hR ⊢; rw [Nat.succ_mul] at hR; omega)
    refine ⟨s', R', cnt', ?_⟩
    have := hc.trans h
    rw [show (x :: Sel).length * (2*m+2) = 1 + (2*m+1) + Sel.length * (2*m+2) by
      simp [Nat.succ_mul]; omega]
    simpa [pairRows, packets] using this

theorem row_halt (s : Bool) (R S Bw rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) (f : ℕ) :
    namedRun (f+1) (.row s) (mk R S Bw [] W cnt) rev = some rev.reverse :=
  run_halt (by simp [table, mk]) f

theorem pairRows_take (m : ℕ) : ∀ (sel R : Word) (k : ℕ), sel.length * m ≤ k →
    pairRows m sel (R.take k) = pairRows m sel R := by
  intro sel
  induction sel with
  | nil => intro R k _; rfl
  | cons x sel ih =>
    intro R k hk
    simp only [List.length_cons, Nat.succ_mul] at hk
    simp only [pairRows, List.take_take, List.drop_take]
    rw [ih (R.drop m) (k-m) (by omega), Nat.min_eq_left (by omega)]

theorem fits_level (N : ℕ) : budget (level N) ≤ N :=
  Nat.findGreatest_spec (P := fun k => budget k ≤ N) (Nat.zero_le N) (by simp [budget, items, width])

open TCS7167RowMachine in
theorem namedRun_exact (w : Word) :
    (namedRun (formatterFuel w.length) (.init 0) (fun r => if r = .raw then w else []) [] =
      some (formatInput w)) ∧
    namedRun (formatterFuel w.length - 1) (.init 0) (fun r => if r = .raw then w else []) [] = none := by
  rw [← formatByScan_eq]
  obtain ⟨c, hc⟩ : ∃ c, scanLength w.length = c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, side w.length = s := ⟨_, rfl⟩
  have hdim := dimensions w.length
  rw [hc] at hdim
  have hfit := fits_level w.length
  have hnm : c.count + c.count * c.rowWidth ≤ w.length := by
    rw [hdim.1, hdim.2]; exact hfit
  simp only [formatByScan, hc]
  generalize hn : c.count = n at hnm ⊢
  generalize hm : c.rowWidth = m at hnm ⊢
  have hscan := scan_phase_exact w w.length le_rfl
  have hend : scanCfg w w.length = (.scan s, mk [] w.reverse [] [] c.wait (cntOf s c), []) := by
    simp [scanCfg, hc, hs]
  rw [hend] at hscan
  have h1 : Leads (.scan s, mk [] w.reverse [] [] c.wait (cntOf s c), [])
      (.restore s, mk [] w.reverse [] [] c.wait (cntOf s c), []) 1 :=
    Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  have h2 := restore_loop s [] [] [] c.wait (cntOf s c) w.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := restore_done s w [] [] [] c.wait (cntOf s c)
  have h4 := header_loop s w [] [] [] c.wait m (cntOf s c) [] (by simp [cntOf, get, hm])
  have h5 := take_loop s [] [] (false :: (List.replicate m true ++ [])) c.wait n w []
    (mvW s m (cntOf s c)) (by simp [mvW, cntOf, get, hn]) (by omega)
  have h6 := restoreSel_loop s (w.drop n) [] (false :: (List.replicate m true ++ [])) c.wait
    (fun b g => if b = s ∧ g = .count then 0 else mvW s m (cntOf s c) b g)
    ((w.take n).reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_take,
    Nat.min_eq_left (show n ≤ w.length by omega)] at h6
  obtain ⟨s', R', cnt', h7⟩ := rows_loop m [] [] c.wait (w.take n) (!s) (w.drop n)
    (fun b g => if b = s ∧ g = .count then 0 else mvW s m (cntOf s c) b g)
    (false :: List.replicate m true)
    (by simp [mvW, cntOf, get, hm]) (by simp [mvW, cntOf, get, hm])
    (by simp; rw [Nat.min_eq_left (by omega)]; omega)
  simp only [List.append_nil] at h4 h5
  have hall := (((((((init_phase w).trans hscan).trans h1).trans h2).trans h3).trans h4).trans
    h5).trans h6 |>.trans h7
  let ticks := 43 + (w.length + crossingTicks w.length) + 1 + w.length + 1 +
    (m+1) + (n+1) + (n+1) + (w.take n).length * (2*m+2)
  have hf : formatterFuel w.length = ticks + 1 := by
    simp only [formatterFuel,ticks,← hdim.1,← hdim.2,hn,hm,List.length_take,
      Nat.min_eq_left (show n ≤ w.length by omega)]
    omega
  rw [hf,Nat.add_sub_cancel]
  constructor
  · rw [hall 1, row_halt]
    congr 1
    rw [pairRows_take m (w.take n) (w.drop n) (n*m) (by simp; rw [Nat.min_eq_left (by omega)])]
    simp [encode]
  · simpa only [Nat.add_zero] using (hall 0).trans (show _ = none from rfl)

theorem namedRun_correct (w : Word) :
    namedRun (polyBound 200 2 w.length) (.init 0) (fun r => if r = .raw then w else []) [] =
      some (formatInput w) := by
  have h := formatterFuel_le w.length
  have h' : formatterFuel w.length ≤ polyBound 200 2 w.length := by
    simp only [polyBound, pow_one] at h ⊢; nlinarith
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le h'
  rw [hg]
  exact run_mono (namedRun_exact w).1 g

end TCS7167Formatter

namespace TCS7167Packing
open Atlas500.B AtlasBitStacks TCS7167PackedSubsetSum TCS7167RowMachine

private theorem digit_length (w : Word) : (digits w).length = 2*w.length + 1 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [digits,List.length_cons,ih]; omega

private theorem row_length_bound (m : ℕ) (sel data : Word) :
    (packets (pairRows m sel data)).length ≤ sel.length * (2*m+2) := by
  induction sel generalizing data with
  | nil => simp [pairRows,packets]
  | cons b sel ih =>
    have h := ih (data.drop m)
    simp only [pairRows,packets,List.length_cons,List.length_append,digit_length,List.length_take]
    conv_rhs => rw [Nat.succ_mul]
    omega

theorem format_length_bound (w : Word) : (formatInput w).length + 1 ≤ 3*(w.length+1) := by
  let k := level w.length
  let n := items k
  let m := width k
  have hf : n + n*m ≤ w.length := TCS7167Formatter.fits_level w.length
  have hm : m ≤ w.length := by
    by_cases h : k = 0
    · simp [m,h,width,items]
    · have hp : 0 < n := by simpa [n,items] using (Nat.pow_pos (Nat.pos_of_ne_zero h) (n := 2))
      have := Nat.mul_le_mul_right m hp
      omega
  have hl := row_length_bound m (w.take n) ((w.drop n).take (n*m))
  simp only [List.length_take, Nat.min_eq_left (show n ≤ w.length by omega)] at hl
  change (encode m (pairRows m (w.take n) ((w.drop n).take (n*m)))).length + 1 ≤ _
  simp only [encode,List.length_append,List.length_replicate,List.length_cons]
  have he : n*(2*m+2) = 2*(n*m+n) := by ring
  omega

/-- One deterministic Atlas machine computes the entire tagged public instance
in a linear number of machine steps, for every input word. -/
theorem candidate_linear_time :
    ∃ M : TM, ∀ w : Word, det M w (144*(w.length+1)) = some (candidate w) := by
  obtain ⟨M,hM⟩ := compile_pipeline TCS7167Formatter.program TCS7167RowMachine.program
  refine ⟨AtlasLengthPrefix.wrap M, fun w => ?_⟩
  have hp := (TCS7167Formatter.run_initial _ w).trans (TCS7167Formatter.namedRun_exact w).1
  have hq := transduce_clock (formatInput w)
  have htime : polyBound 6 1 (formatInput w).length + 1 + (formatInput w).length +
      formatterFuel w.length ≤ 71*(w.length+1) := by
    have hf := formatterFuel_le w.length
    have hl := format_length_bound w
    simp only [polyBound,pow_one] at hf ⊢
    omega
  have h := hM _ _ _ _ _ _ hp hq htime
  rw [show 144*(w.length+1) = 2*(71*(w.length+1))+2*(w.length+1) by ring,
    AtlasLengthPrefix.wrap_det, h, payload_via_machine, TCS7167BitEvaluator.candidate_eq]
  rfl

end TCS7167Packing

theorem solution : ∃ M : Atlas500.B.TM, ∀ w : Atlas500.B.Word, Atlas500.B.det M w (144*(w.length+1)) = some (TCS7167PackedSubsetSum.candidate w) := TCS7167Packing.candidate_linear_time
