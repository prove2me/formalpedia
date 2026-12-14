-- Prove2me | solution 1 for Atlas500.B.stackFP_iff_fp
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:15:05.797976+00:00
-- url     : https://prove2.me/submissions/17127cf0-53dc-4445-af52-35fdf9254596

import Mathlib
import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
/-! ===== Solutions.AtlasFP_bit_stacks ===== -/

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

/-! ===== Solutions.Atlas_stack_sim ===== -/

/-! # A bit-stack program simulates an Atlas tape machine

Each tape is held by two stacks per nonblank symbol: `R` for the cells from the
head rightwards, `L` for the cells to its left, with a one-hot encoding of the
cell alphabet, so that a blank cell is "all stacks silent" and an exhausted
stack is a blank region. A tape machine step becomes three stack steps. -/

namespace AtlasStackSim
open Atlas500.B AtlasBitStacks

variable {M : TM}

/-! ## Stacks, indexed by slots rather than by numbers -/

/-- `inl` is the input stack, `inr (inl ())` the reversal buffer, and
`inr (inr (k, i, side))` carries bit `i` of tape `k`, on the right (`false`)
or the left (`true`) of its head. -/
abbrev Slot (M : TM) :=
  Unit ⊕ (Unit ⊕ (Fin (M.tapes+1) × Fin (M.symbols+2) × Bool))

abbrev inpS (M : TM) : Slot M := .inl ()
abbrev bufS (M : TM) : Slot M := .inr (.inl ())
abbrev tapeS (k : Fin (M.tapes+1)) (i : Fin (M.symbols+2)) (side : Bool) : Slot M :=
  .inr (.inr (k, i, side))

def nst (M : TM) : ℕ := Fintype.card (Slot M) - 1

theorem card_slot (M : TM) : Fintype.card (Slot M) = nst M + 1 := by
  have h : 0 < Fintype.card (Slot M) := Fintype.card_pos
  simp only [nst]
  omega

/-- The slot numbering, arranged so that the input stack is stack `0`. -/
noncomputable def ix (M : TM) : Slot M ≃ Fin (nst M + 1) :=
  let e := (Fintype.equivFin (Slot M)).trans (finCongr (card_slot M))
  e.trans (Equiv.swap (e (inpS M)) 0)

@[simp] theorem ix_inp (M : TM) : ix M (inpS M) = 0 := by
  simp [ix, Equiv.swap_apply_left]

theorem ix_eq_zero_iff (s : Slot M) : ix M s = 0 ↔ s = inpS M := by
  constructor
  · intro h
    have := (ix M).injective (h.trans (ix_inp M).symm)
    exact this
  · intro h; rw [h]; exact ix_inp M

/-- A bank, described slot by slot. -/
noncomputable def mkB (M : TM) (st : Slot M → Word) : Bank (nst M) := fun z => st ((ix M).symm z)

@[simp] theorem mkB_app (st : Slot M → Word) (s : Slot M) : mkB M st (ix M s) = st s := by
  simp [mkB]

/-- The edits, described slot by slot. -/
noncomputable def mkE (M : TM) (ed : Slot M → Edit) : Fin (nst M + 1) → Edit := fun z => ed ((ix M).symm z)

theorem mkB_effect (st : Slot M → Word) (ed : Slot M → Edit) :
    (fun z => (mkE M ed z).apply (mkB M st z)) = mkB M (fun s => (ed s).apply (st s)) := by
  funext z; simp [mkE, mkB]

/-- The stack tops, read slot by slot. -/
noncomputable def topS (M : TM) (top : Fin (nst M + 1) → Option Bool) : Slot M → Option Bool :=
  fun s => top (ix M s)

@[simp] theorem topS_mkB (st : Slot M → Word) :
    topS M (fun z => (mkB M st z)[0]?) = fun s => (st s)[0]? := by
  funext s; simp [topS]

theorem input_mkB (w : Word) :
    input (nst M) w = mkB M (fun s => if s = inpS M then w else []) := by
  funext z
  show (if z = 0 then w else []) = _
  simp only [mkB]
  by_cases h : (ix M).symm z = inpS M
  · rw [if_pos h, if_pos (by rw [← Equiv.apply_symm_apply (ix M) z, h, ix_inp])]
  · refine (if_neg (fun hc : z = 0 => h ?_)).trans (if_neg h).symm
    apply (ix_eq_zero_iff ((ix M).symm z)).mp
    rw [Equiv.apply_symm_apply, hc]

/-! ## Stack contents as functions of an offset -/

/-- The stack whose `d`-th element from the top is `f d`. -/
def stackOf (f : ℕ → Bool) (len : ℕ) : Word := (List.range len).map f

@[simp] theorem stackOf_zero (f : ℕ → Bool) : stackOf f 0 = [] := rfl

theorem stackOf_top (f : ℕ → Bool) (len : ℕ) :
    (stackOf f len)[0]? = if 0 < len then some (f 0) else none := by
  cases len with
  | zero => simp [stackOf]
  | succ l => simp [stackOf, List.range_succ_eq_map]

theorem stackOf_tail (f : ℕ → Bool) (len : ℕ) :
    (stackOf f len).tail = stackOf (fun d => f (d+1)) (len - 1) := by
  cases len with
  | zero => simp [stackOf]
  | succ l => simp [stackOf, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem stackOf_cons (f : ℕ → Bool) (len : ℕ) (b : Bool) :
    b :: stackOf f len = stackOf (fun d => if d = 0 then b else f (d-1)) (len + 1) := by
  simp only [stackOf, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
  simp

theorem stackOf_congr {f g : ℕ → Bool} {len len' : ℕ} (hl : len = len')
    (h : ∀ d, d < len' → f d = g d) : stackOf f len = stackOf g len' := by
  subst hl
  simp only [stackOf]
  exact List.map_congr_left (fun d hd => h d (List.mem_range.mp hd))

/-! ## One-hot encoding of the cell alphabet -/

/-- Symbol `c` lights stack `c-1`; the blank symbol `0` lights none. -/
def enc (c : Fin (M.symbols+3)) : Fin (M.symbols+2) → Bool := fun i => decide (i.val + 1 = c.val)

@[simp] theorem enc_zero : enc (M := M) 0 = fun _ => false := by
  funext i; simp [enc]

theorem enc_inj : Function.Injective (enc (M := M)) := by
  intro c c' h
  rcases Nat.eq_zero_or_pos c.val with hc | hc
  · rcases Nat.eq_zero_or_pos c'.val with hc' | hc'
    · exact Fin.ext (by omega)
    · obtain ⟨v, hv⟩ : ∃ v, c'.val = v + 1 := ⟨c'.val - 1, by omega⟩
      have hvlt : v < M.symbols + 2 := by have := c'.isLt; omega
      have hb := congrFun h ⟨v, hvlt⟩
      simp only [enc, decide_eq_decide] at hb
      omega
  · obtain ⟨v, hv⟩ : ∃ v, c.val = v + 1 := ⟨c.val - 1, by omega⟩
    have hvlt : v < M.symbols + 2 := by have := c.isLt; omega
    have hb := congrFun h ⟨v, hvlt⟩
    simp only [enc, decide_eq_decide] at hb
    exact Fin.ext (by omega)

open Classical in
/-- The symbol a tape's stack tops stand for; an exhausted stack reads blank. -/
noncomputable def decTops (g : Fin (M.symbols+2) → Option Bool) : Fin (M.symbols+3) :=
  Function.invFun (enc (M := M)) (fun i => (g i).getD false)

theorem decTops_eq (g : Fin (M.symbols+2) → Option Bool) (c : Fin (M.symbols+3))
    (h : ∀ i, (g i).getD false = enc c i) : decTops g = c := by
  have : (fun i => (g i).getD false) = enc c := funext h
  simp only [decTops, this]
  exact Function.leftInverse_invFun enc_inj c

/-! ## The invariant -/

/-- Cell at offset `d` from the head: to its left when `side`, else from it rightwards. -/
def cell (C : Config M) (k : Fin (M.tapes+1)) (side : Bool) (d : ℕ) : Fin (M.symbols+3) :=
  C.cells k (if side then C.head k - 1 - d else C.head k + d)

/-- One side of one tape is held by its stacks, with everything past them blank. -/
def EncSide (C : Config M) (st : Slot M → Word) (k : Fin (M.tapes+1)) (side : Bool) : Prop :=
  ∃ len : ℕ, (∀ i, st (tapeS k i side) = stackOf (fun d => enc (cell C k side d) i) len)
    ∧ (∀ d, len ≤ d → cell C k side d = 0)

def Encodes (C : Config M) (st : Slot M → Word) : Prop := ∀ k side, EncSide C st k side

theorem read_eq {C : Config M} {st : Slot M → Word} (h : Encodes C st) (k : Fin (M.tapes+1)) :
    decTops (fun i => (st (tapeS k i false))[0]?) = C.cells k (C.head k) := by
  obtain ⟨len, hcont, hblank⟩ := h k false
  have hc0 : cell C k false 0 = C.cells k (C.head k) := by
    simp [cell]
  refine decTops_eq _ _ (fun i => ?_)
  rw [hcont i, stackOf_top]
  by_cases hl : 0 < len
  · rw [if_pos hl, hc0]; rfl
  · rw [if_neg hl]
    have hz : cell C k false 0 = 0 := hblank 0 (by omega)
    rw [← hc0, hz, enc_zero]
    rfl

/-! ## The simulating program -/

abbrev Act (M : TM) := Fin (M.states+1) × (Fin (M.tapes+1) → Fin (M.symbols+3))

inductive Ctl (M : TM) where
  | rev
  | load
  | A (q : Fin (M.states+1))
  | B (a : Act M)
  | C (a : Act M)

/-- The symbol that `initial` writes for an input bit. -/
def symOf (b : Bool) : Fin (M.symbols+3) := if b then 2 else 1

/-- The edits of each phase, named so that proofs and program agree. -/
def edRev (b : Bool) : Slot M → Edit := fun s =>
  if s = inpS M then .pop else if s = bufS M then .push b else .keep

def edLoad (b : Bool) : Slot M → Edit := fun s =>
  match s with
  | .inr (.inl ()) => .pop
  | .inr (.inr (k, i, side)) => if k = 0 ∧ side = false then .push (enc (symOf b) i) else .keep
  | _ => .keep

def edA (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move) :
    Slot M → Edit := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      if side then (match mv k with | .right => .push (enc (wr k) i) | _ => .keep) else .pop
  | _ => .keep

def edB (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move) :
    Slot M → Edit := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      if side then .keep else (match mv k with | .right => .keep | _ => .push (enc (wr k) i))
  | _ => .keep

def edC (mv : Fin (M.tapes+1) → Move) (g : Fin (M.tapes+1) → Fin (M.symbols+2) → Bool) :
    Slot M → Edit := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      (match mv k with
       | .left => if side then .pop else .push (g k i)
       | _ => .keep)
  | _ => .keep

open Classical in
noncomputable def simProg (M : TM) : Program (Ctl M) (nst M) where
  start := .rev
  table pc top :=
    match pc with
    | .rev =>
      match topS M top (inpS M) with
      | none => some (.load, mkE M (fun _ => .keep), none)
      | some b => some (.rev, mkE M (edRev b), none)
    | .load =>
      match topS M top (bufS M) with
      | none => some (.A 0, mkE M (fun _ => .keep), none)
      | some b => some (.load, mkE M (edLoad b), none)
    | .A q =>
      let sym : Fin (M.tapes+1) → Fin (M.symbols+3) :=
        fun k => decTops (fun i => topS M top (tapeS k i false))
      match M.table q sym false with
      | .halt => none
      | .step _ wr mv out => some (.B (q, sym), mkE M (edA wr mv), out)
    | .B (q, sym) =>
      match M.table q sym false with
      | .halt => none
      | .step _ wr mv _ => some (.C (q, sym), mkE M (edB wr mv), none)
    | .C (q, sym) =>
      match M.table q sym false with
      | .halt => none
      | .step next _ mv _ =>
        some (.A next, mkE M (edC mv (fun k i => (topS M top (tapeS k i true)).getD false)), none)

/-! ## One machine step is three stack steps -/

theorem tbl_A {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table C.q (fun k => C.cells k (C.head k)) false = .step next wr mv out) :
    (simProg M).table (.A C.q) (fun z => (mkB M st z)[0]?)
      = some (.B (C.q, fun k => C.cells k (C.head k)), mkE M (edA wr mv), out) := by
  have hsym : (fun k => decTops (fun i => topS M (fun z => (mkB M st z)[0]?) (tapeS k i false)))
      = fun k => C.cells k (C.head k) := by
    funext k
    rw [topS_mkB]
    exact read_eq h k
  simp only [simProg, hsym, hstep]

theorem tbl_B {q : Fin (M.states+1)} {sym : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table q sym false = .step next wr mv out)
    (top : Fin (nst M + 1) → Option Bool) :
    (simProg M).table (.B (q, sym)) top = some (.C (q, sym), mkE M (edB wr mv), none) := by
  simp only [simProg, hstep]

theorem tbl_C {q : Fin (M.states+1)} {sym : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table q sym false = .step next wr mv out) (st : Slot M → Word) :
    (simProg M).table (.C (q, sym)) (fun z => (mkB M st z)[0]?)
      = some (.A next, mkE M (edC mv (fun k i => ((st (tapeS k i true))[0]?).getD false)), none) := by
  simp only [simProg, hstep, topS_mkB]

/-- The stacks after the three phases of one machine step. -/
def edits3 (st : Slot M → Word) (wr : Fin (M.tapes+1) → Fin (M.symbols+3))
    (mv : Fin (M.tapes+1) → Move) : Slot M → Word := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      (match mv k with
       | .right => if side then enc (wr k) i :: st (tapeS k i true) else (st (tapeS k i false)).tail
       | .stay => if side then st (tapeS k i true)
                  else enc (wr k) i :: (st (tapeS k i false)).tail
       | .left => if side then (st (tapeS k i true)).tail
                  else ((st (tapeS k i true))[0]?).getD false ::
                        enc (wr k) i :: (st (tapeS k i false)).tail)
  | s => st s

theorem three_run {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table C.q (fun k => C.cells k (C.head k)) false = .step next wr mv out)
    (rev : Word) (f : ℕ) :
    run (simProg M) (f+3) (.A C.q) (mkB M st) rev
      = run (simProg M) f (.A next) (mkB M (edits3 st wr mv)) (out.toList ++ rev) := by
  rw [show f+3 = ((f+1)+1)+1 by ring, run, tbl_A h hstep]
  dsimp only
  rw [mkB_effect, run, tbl_B hstep]
  dsimp only
  rw [mkB_effect, run, tbl_C hstep]
  dsimp only
  rw [mkB_effect]
  simp only [Option.toList_none, List.nil_append]
  refine congrArg
    (fun b : Slot M → Word => run (simProg M) f (.A next) (mkB M b) (out.toList ++ rev)) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => rfl
  | .inr (.inr (k, i, side)) =>
    cases side <;> cases hm : mv k <;>
      simp [edits3, edA, edB, edC, hm, Edit.apply]

/-! ## The invariant is preserved -/

theorem top_eq {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    (k : Fin (M.tapes+1)) (side : Bool) (i : Fin (M.symbols+2)) :
    ((st (tapeS k i side))[0]?).getD false = enc (cell C k side 0) i := by
  obtain ⟨len, hcont, hblank⟩ := h k side
  rw [hcont i, stackOf_top]
  by_cases hl : 0 < len
  · rw [if_pos hl]; rfl
  · rw [if_neg hl, hblank 0 (by omega), enc_zero]; rfl

/-- The configuration `sim` moves to. -/
def nextCfg (C : Config M) (next : Fin (M.states+1))
    (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move)
    (out : Option Bool) : Config M where
  q := next
  head := fun i => match mv i with
    | .left => C.head i - 1 | .stay => C.head i | .right => C.head i + 1
  cells := fun i j => if j = C.head i then wr i else C.cells i j
  revOutput := out.toList ++ C.revOutput

theorem cell_next_miss {C : Config M} {next : Fin (M.states+1)}
    {wr : Fin (M.tapes+1) → Fin (M.symbols+3)} {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    {k : Fin (M.tapes+1)} {side : Bool} {d : ℕ} {pos : ℤ}
    (hpos : (if side then (nextCfg C next wr mv out).head k - 1 - (d:ℤ)
             else (nextCfg C next wr mv out).head k + (d:ℤ)) = pos)
    (hne : pos ≠ C.head k) :
    cell (nextCfg C next wr mv out) k side d = C.cells k pos := by
  have h1 : cell (nextCfg C next wr mv out) k side d
      = (nextCfg C next wr mv out).cells k pos := by rw [← hpos]; rfl
  rw [h1]
  show (if pos = C.head k then wr k else C.cells k pos) = _
  rw [if_neg hne]

theorem cell_next_hit {C : Config M} {next : Fin (M.states+1)}
    {wr : Fin (M.tapes+1) → Fin (M.symbols+3)} {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    {k : Fin (M.tapes+1)} {side : Bool} {d : ℕ}
    (hpos : (if side then (nextCfg C next wr mv out).head k - 1 - (d:ℤ)
             else (nextCfg C next wr mv out).head k + (d:ℤ)) = C.head k) :
    cell (nextCfg C next wr mv out) k side d = wr k := by
  have h1 : cell (nextCfg C next wr mv out) k side d
      = (nextCfg C next wr mv out).cells k (C.head k) := by rw [← hpos]; rfl
  rw [h1]
  show (if C.head k = C.head k then wr k else C.cells k (C.head k)) = _
  rw [if_pos rfl]

theorem cellR_eq (C : Config M) (k : Fin (M.tapes+1)) (d : ℕ) (pos : ℤ)
    (h : C.head k + (d:ℤ) = pos) : C.cells k pos = cell C k false d := by
  rw [← h]; rfl

theorem cellL_eq (C : Config M) (k : Fin (M.tapes+1)) (d : ℕ) (pos : ℤ)
    (h : C.head k - 1 - (d:ℤ) = pos) : C.cells k pos = cell C k true d := by
  rw [← h]; rfl

theorem encodes_step {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    (next : Fin (M.states+1)) (wr : Fin (M.tapes+1) → Fin (M.symbols+3))
    (mv : Fin (M.tapes+1) → Move) (out : Option Bool) :
    Encodes (nextCfg C next wr mv out) (edits3 st wr mv) := by
  intro k side
  obtain ⟨lenR, contR, blankR⟩ := h k false
  obtain ⟨lenL, contL, blankL⟩ := h k true
  cases hm : mv k with
  | right =>
    cases side with
    | false =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k false d = cell C k false (d+1) := by
        intro d
        rw [cell_next_miss (pos := C.head k + ((d:ℤ)+1))
          (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
        exact cellR_eq C k (d+1) _ (by push_cast; ring)
      refine ⟨lenR - 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contR i, stackOf_tail]
        exact stackOf_congr rfl (fun d _ => by rw [hc d])
      · rw [hc d]; exact blankR (d+1) (by omega)
    | true =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k true d
          = if d = 0 then wr k else cell C k true (d-1) := by
        intro d
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          rw [if_pos rfl]
          exact cell_next_hit (by simp only [nextCfg, hm]; push_cast; ring)
        · rw [if_neg (by omega), cell_next_miss (pos := C.head k - 1 - ((d:ℤ)-1))
            (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
          exact cellL_eq C k (d-1) _ (by push_cast [Nat.cast_sub hd0]; ring)
      refine ⟨lenL + 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contL i, stackOf_cons]
        refine stackOf_congr rfl (fun d _ => ?_)
        rw [hc d]
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [hc d, if_neg (by omega)]
        exact blankL (d-1) (by omega)
  | stay =>
    cases side with
    | false =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k false d
          = if d = 0 then wr k else cell C k false d := by
        intro d
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          rw [if_pos rfl]
          exact cell_next_hit (by simp only [nextCfg, hm]; push_cast; ring)
        · rw [if_neg (by omega), cell_next_miss (pos := C.head k + (d:ℤ))
            (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
          exact cellR_eq C k d _ rfl
      refine ⟨(lenR - 1) + 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contR i, stackOf_tail, stackOf_cons]
        refine stackOf_congr rfl (fun d _ => ?_)
        rw [hc d]
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp
        · rw [if_neg (by omega), if_neg (by omega)]
          congr 2
          omega
      · rw [hc d, if_neg (by omega)]
        exact blankR d (by omega)
    | true =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k true d = cell C k true d := by
        intro d
        rw [cell_next_miss (pos := C.head k - 1 - (d:ℤ))
          (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
        exact cellL_eq C k d _ rfl
      refine ⟨lenL, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contL i]
        exact stackOf_congr rfl (fun d _ => by rw [hc d])
      · rw [hc d]; exact blankL d hd
  | left =>
    cases side with
    | false =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k false d
          = if d = 0 then cell C k true 0 else if d = 1 then wr k else cell C k false (d-1) := by
        intro d
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          rw [if_pos rfl, cell_next_miss (pos := C.head k - 1 - ((0:ℕ):ℤ))
            (by simp only [nextCfg, hm]; push_cast; ring) (by push_cast; omega)]
          exact cellL_eq C k 0 _ rfl
        · rw [if_neg (by omega)]
          by_cases hd1 : d = 1
          · subst hd1
            rw [if_pos rfl]
            exact cell_next_hit (by simp only [nextCfg, hm]; push_cast; ring)
          · rw [if_neg hd1, cell_next_miss (pos := C.head k + ((d:ℤ)-1))
              (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
            exact cellR_eq C k (d-1) _ (by push_cast [Nat.cast_sub hd0]; ring)
      refine ⟨(lenR - 1) + 1 + 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [top_eq h k true i, contR i, stackOf_tail, stackOf_cons, stackOf_cons]
        refine stackOf_congr rfl (fun d _ => ?_)
        rw [hc d]
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp
        · rw [if_neg (by omega)]
          by_cases hd1 : d = 1
          · subst hd1; simp
          · rw [if_neg hd1, if_neg (by omega), if_neg (by omega)]
            congr 2
            omega
      · rw [hc d, if_neg (by omega), if_neg (by omega)]
        exact blankR (d-1) (by omega)
    | true =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k true d = cell C k true (d+1) := by
        intro d
        rw [cell_next_miss (pos := C.head k - 1 - ((d:ℤ)+1))
          (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
        exact cellL_eq C k (d+1) _ (by push_cast; ring)
      refine ⟨lenL - 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contL i, stackOf_tail]
        exact stackOf_congr rfl (fun d _ => by rw [hc d])
      · rw [hc d]; exact blankL (d+1) (by omega)

/-! ## The whole run -/

theorem tbl_A_halt {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    (hhalt : M.table C.q (fun k => C.cells k (C.head k)) false = .halt) :
    (simProg M).table (.A C.q) (fun z => (mkB M st z)[0]?) = none := by
  have hsym : (fun k => decTops (fun i => topS M (fun z => (mkB M st z)[0]?) (tapeS k i false)))
      = fun k => C.cells k (C.head k) := by
    funext k
    rw [topS_mkB]
    exact read_eq h k
  simp only [simProg, hsym, hhalt]

theorem sim_run : ∀ (t : ℕ) (C : Config M) (st : Slot M → Word), Encodes C st →
    ∀ ans : Word, sim M t (fun _ => false) C = some ans →
    ∀ f : ℕ, run (simProg M) (f + 3*t) (.A C.q) (mkB M st) C.revOutput = some ans := by
  intro t
  induction t with
  | zero => intro C st _ ans hans; simp [sim] at hans
  | succ t ih =>
    intro C st hEnc ans hans f
    rw [sim] at hans
    cases hstep : M.table C.q (fun i => C.cells i (C.head i)) false with
    | halt =>
      rw [hstep] at hans
      simp only [Option.some.injEq] at hans
      rw [show f + 3*(t+1) = (f + 3*t + 2) + 1 by ring, run, tbl_A_halt hEnc hstep, hans]
    | step next wr mv out =>
      rw [hstep] at hans
      have hnext := ih (nextCfg C next wr mv out) (edits3 st wr mv)
        (encodes_step hEnc next wr mv out) ans (by
          refine hans.symm ▸ ?_
          congr 1) f
      rw [show f + 3*(t+1) = (f + 3*t) + 3 by ring,
        three_run hEnc hstep C.revOutput (f + 3*t)]
      exact hnext

/-! ## Loading the input -/

/-- Input stack `u`, reversal buffer `v`, tape `0` holding `y` to the right of its head. -/
def stB (u v : Word) (y : Fin (M.symbols+2) → Word) : Slot M → Word := fun s =>
  match s with
  | .inl () => u
  | .inr (.inl ()) => v
  | .inr (.inr (k, i, side)) => if k = 0 ∧ side = false then y i else []

theorem tbl_rev_cons (b : Bool) (u v : Word) (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .rev (fun z => (mkB M (stB (b :: u) v y) z)[0]?)
      = some (.rev, mkE M (edRev b), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem tbl_rev_nil (v : Word) (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .rev (fun z => (mkB M (stB [] v y) z)[0]?)
      = some (.load, mkE M (fun _ => .keep), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem tbl_load_cons (b : Bool) (v : Word) (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .load (fun z => (mkB M (stB [] (b :: v) y) z)[0]?)
      = some (.load, mkE M (edLoad b), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem tbl_load_nil (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .load (fun z => (mkB M (stB [] [] y) z)[0]?)
      = some (.A 0, mkE M (fun _ => .keep), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem rev_step (b : Bool) (u v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .rev (mkB M (stB (b :: u) v y)) rev
      = run (simProg M) f .rev (mkB M (stB u (b :: v) y)) rev := by
  rw [run, tbl_rev_cons]
  dsimp only
  rw [mkB_effect]
  simp only [Option.toList_none, List.nil_append]
  refine congrArg (fun z : Slot M → Word => run (simProg M) f .rev (mkB M z) rev) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => rfl
  | .inr (.inr (k, i, side)) => simp [stB, edRev, Edit.apply]

theorem load_step (b : Bool) (v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .load (mkB M (stB [] (b :: v) y)) rev
      = run (simProg M) f .load (mkB M (stB [] v (fun i => enc (symOf b) i :: y i))) rev := by
  rw [run, tbl_load_cons]
  dsimp only
  rw [mkB_effect]
  simp only [Option.toList_none, List.nil_append]
  refine congrArg (fun z : Slot M → Word => run (simProg M) f .load (mkB M z) rev) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => rfl
  | .inr (.inr (k, i, side)) =>
    by_cases hk : k = 0 ∧ side = false
    · simp [stB, edLoad, Edit.apply, hk.1, hk.2]
    · simp [stB, edLoad, Edit.apply, hk]

theorem rev_run : ∀ (u v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ),
    run (simProg M) (f + u.length) .rev (mkB M (stB u v y)) rev
      = run (simProg M) f .rev (mkB M (stB [] (u.reverse ++ v) y)) rev := by
  intro u
  induction u with
  | nil => intro v y rev f; simp
  | cons b u ih =>
    intro v y rev f
    rw [show f + (b :: u).length = (f + u.length) + 1 by simp; ring, rev_step, ih (b :: v) y rev f]
    simp

theorem load_run : ∀ (v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ),
    run (simProg M) (f + v.length) .load (mkB M (stB [] v y)) rev
      = run (simProg M) f .load
        (mkB M (stB [] [] (fun i => (v.reverse.map (fun b => enc (symOf b) i)) ++ y i))) rev := by
  intro v
  induction v with
  | nil => intro y rev f; simp
  | cons b v ih =>
    intro y rev f
    rw [show f + (b :: v).length = (f + v.length) + 1 by simp; ring, load_step,
      ih (fun i => enc (symOf b) i :: y i) rev f]
    refine congrArg (fun z : Slot M → Word => run (simProg M) f .load (mkB M z) rev) ?_
    funext s
    match s with
    | .inl () => rfl
    | .inr (.inl ()) => rfl
    | .inr (.inr (k, i, side)) =>
      by_cases hk : k = 0 ∧ side = false
      · simp [stB, hk.1, hk.2]
      · simp [stB, hk]

theorem keep_bank (y : Slot M → Word) :
    (fun s => (Edit.keep.apply (y s))) = y := by funext s; rfl

theorem rev_to_load (v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .rev (mkB M (stB [] v y)) rev
      = run (simProg M) f .load (mkB M (stB [] v y)) rev := by
  rw [run, tbl_rev_nil]
  dsimp only
  rw [mkB_effect, keep_bank]
  simp

theorem load_to_A (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .load (mkB M (stB [] [] y)) rev
      = run (simProg M) f (.A 0) (mkB M (stB [] [] y)) rev := by
  rw [run, tbl_load_nil]
  dsimp only
  rw [mkB_effect, keep_bank]
  simp

theorem input_stB (w : Word) : input (nst M) w = mkB M (stB w [] (fun _ => [])) := by
  rw [input_mkB]
  refine congrArg (mkB M) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => simp [stB]
  | .inr (.inr (k, i, side)) => simp [stB]

theorem symOf_match (b : Bool) :
    (match (some b : Option Bool) with
      | none => (0 : Fin (M.symbols+3)) | some false => 1 | some true => 2) = symOf b := by
  cases b <;> rfl

theorem encodes_initial (w : Word) :
    Encodes (initial M w) (stB [] [] (fun i => w.map (fun b => enc (symOf b) i))) := by
  intro k side
  cases side with
  | false =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨w.length, fun i => ?_, fun d hd => ?_⟩
      · show w.map (fun b => enc (symOf b) i) = _
        refine List.ext_getElem (by simp [stackOf]) (fun d h1 h2 => ?_)
        simp only [List.getElem_map, stackOf, List.getElem_range]
        have hdw : d < w.length := by simpa using h1
        congr 1
        show symOf w[d] = (initial M w).cells 0 (0 + (d:ℤ))
        simp only [initial]
        rw [if_pos ⟨trivial, by positivity⟩,
          show ((0 : ℤ) + (d:ℤ)).toNat = d by simp, List.getElem?_eq_getElem hdw]
        exact (symOf_match w[d]).symm
      · show (initial M w).cells 0 (0 + (d:ℤ)) = 0
        simp only [initial]
        rw [if_pos ⟨trivial, by positivity⟩, show ((0 : ℤ) + (d:ℤ)).toNat = d by simp,
          List.getElem?_eq_none (by omega)]
    · refine ⟨0, fun i => ?_, fun d _ => ?_⟩
      · show (if k = 0 ∧ false = false then _ else []) = _
        rw [if_neg (by simp [hk0])]
        rfl
      · show (initial M w).cells k (0 + (d:ℤ)) = 0
        simp only [initial]
        rw [if_neg (by rintro ⟨h1, -⟩; exact hk0 h1)]
  | true =>
    refine ⟨0, fun i => ?_, fun d _ => ?_⟩
    · show (if k = 0 ∧ true = false then _ else []) = _
      rw [if_neg (by simp)]
      rfl
    · show (initial M w).cells k (0 - 1 - (d:ℤ)) = 0
      simp only [initial]
      rw [if_neg (by rintro ⟨-, h2⟩; omega)]

/-! ## The whole simulation -/

theorem simProg_run (T : ℕ) (w ans : Word) (hdet : det M w T = some ans) (f : ℕ) :
    run (simProg M) (f + (2*w.length + 2 + 3*T)) (simProg M).start (input (nst M) w) []
      = some ans := by
  have hlen : (w.reverse).length = w.length := by simp
  rw [show (simProg M).start = (.rev : Ctl M) from rfl, input_stB,
    show f + (2*w.length + 2 + 3*T)
      = (((((f + 3*T) + 1) + (w.reverse).length) + 1) + w.length) by rw [hlen]; ring,
    rev_run w [] (fun _ => []) [] _, show w.reverse ++ ([] : Word) = w.reverse by simp,
    rev_to_load, load_run, load_to_A]
  have hbank : (fun i : Fin (M.symbols+2) =>
        ((w.reverse).reverse.map (fun b => enc (symOf b) i)) ++ ([] : Word))
      = fun i : Fin (M.symbols+2) => w.map (fun b => enc (M := M) (symOf b) i) := by
    funext i; simp
  rw [hbank]
  exact sim_run T (initial M w) _ (encodes_initial w) ans hdet f

/-! ## Relabelling the finite control -/

def relabel {Q Q' : Type} {t : ℕ} (P : Program Q t) (e : Q ≃ Q') : Program Q' t where
  start := e P.start
  table q top := (P.table (e.symm q) top).map (fun x => (e x.1, x.2.1, x.2.2))

theorem relabel_run {Q Q' : Type} {t : ℕ} (P : Program Q t) (e : Q ≃ Q') :
    ∀ (f : ℕ) (q : Q) (bank : Bank t) (rev : Word),
      run (relabel P e) f (e q) bank rev = run P f q bank rev := by
  intro f
  induction f with
  | zero => intro q bank rev; rfl
  | succ f ih =>
    intro q bank rev
    rw [run, run]
    simp only [relabel, Equiv.symm_apply_apply]
    cases hT : P.table q (fun i => (bank i)[0]?) with
    | none => rfl
    | some x =>
      obtain ⟨next, cmd, out⟩ := x
      simp only [Option.map_some]
      exact ih next _ _

/-! ## The control is finite -/

def ctlEquiv (M : TM) : Ctl M ≃
    (Unit ⊕ (Unit ⊕ (Fin (M.states+1) ⊕ (Act M ⊕ Act M)))) where
  toFun c := match c with
    | .rev => .inl ()
    | .load => .inr (.inl ())
    | .A q => .inr (.inr (.inl q))
    | .B a => .inr (.inr (.inr (.inl a)))
    | .C a => .inr (.inr (.inr (.inr a)))
  invFun x := match x with
    | .inl () => .rev
    | .inr (.inl ()) => .load
    | .inr (.inr (.inl q)) => .A q
    | .inr (.inr (.inr (.inl a))) => .B a
    | .inr (.inr (.inr (.inr a))) => .C a
  left_inv c := by cases c <;> rfl
  right_inv x := by
    match x with
    | .inl () => rfl
    | .inr (.inl ()) => rfl
    | .inr (.inr (.inl q)) => rfl
    | .inr (.inr (.inr (.inl a))) => rfl
    | .inr (.inr (.inr (.inr a))) => rfl

instance (M : TM) : Fintype (Ctl M) := Fintype.ofEquiv _ (ctlEquiv M).symm

def nctl (M : TM) : ℕ := Fintype.card (Ctl M) - 1

theorem card_ctl (M : TM) : Fintype.card (Ctl M) = nctl M + 1 := by
  have h : 0 < Fintype.card (Ctl M) := Fintype.card_pos_iff.mpr ⟨.rev⟩
  simp only [nctl]
  omega

noncomputable def ctlFin (M : TM) : Ctl M ≃ Fin (nctl M + 1) :=
  (Fintype.equivFin (Ctl M)).trans (finCongr (card_ctl M))

/-- The relabelled simulator: a bit-stack program with numbered control. -/
noncomputable def simProgFin (M : TM) : Program (Fin (nctl M + 1)) (nst M) :=
  relabel (simProg M) (ctlFin M)

theorem simProgFin_run (T : ℕ) (w ans : Word) (hdet : det M w T = some ans) (f : ℕ) :
    run (simProgFin M) (f + (2*w.length + 2 + 3*T)) (simProgFin M).start (input (nst M) w) []
      = some ans := by
  show run (relabel (simProg M) (ctlFin M)) _ ((ctlFin M) (simProg M).start) _ _ = _
  rw [relabel_run]
  exact simProg_run T w ans hdet f

/-! ## Every polynomial-time function has a bit-stack program -/

theorem stackfp_of_fp {g : Word → Word} (hg : FP g) : StackFP g := by
  obtain ⟨M, B, k, hM⟩ := hg
  refine ⟨nctl M, nst M, 2 + 3*B, max k 1, simProgFin M, fun w => ?_⟩
  set x := w.length + 1 with hx
  have hx1 : 1 ≤ x := by omega
  have h1 : x ≤ x ^ (max k 1) := Nat.le_self_pow (by omega) x
  have h2 : B * x ^ k ≤ B * x ^ (max k 1) :=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_right hx1 (le_max_left _ _))
  have hfit : 2*w.length + 2 + 3*(polyBound B k w.length) ≤ polyBound (2 + 3*B) (max k 1) w.length := by
    simp only [polyBound, ← hx]
    calc 2*w.length + 2 + 3*(B * x ^ k) = 2*x + 3*(B * x^k) := by rw [hx]; ring
      _ ≤ 2*(x ^ (max k 1)) + 3*(B * x ^ (max k 1)) := by omega
      _ = (2 + 3*B) * x ^ (max k 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfit
  rw [hextra, Nat.add_comm (2*w.length + 2 + 3*(polyBound B k w.length)) extra]
  exact simProgFin_run (polyBound B k w.length) w (g w) (hM w) extra

/-- Bit-stack programs compute exactly the polynomial-time word functions. -/
theorem stackFP_iff_fp (g : Word → Word) : StackFP g ↔ FP g := by
  constructor
  · rintro ⟨n, t, B, k, P, hP⟩
    exact AtlasBitStacks.fp_of_program P B k g hP
  · exact stackfp_of_fp

end AtlasStackSim

open Atlas500.B AtlasBitStacks in
theorem solution (g : Word → Word) : StackFP g ↔ FP g :=
  AtlasStackSim.stackFP_iff_fp g