-- Prove2me | solution 1 for BitDFT.compose_keep_input
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T06:28:50.329668+00:00
-- url     : https://prove2.me/submissions/be513d35-e304-480f-9aa6-585796fca441

import Definitions.hex_ec.hex_43.Def_BitDFT_Encoding
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Classical
noncomputable section

namespace CKI
open IntMul

def bitIdx (b : Bool) : Fin 5 := if b then 3 else 2

def core (M : MultitapeTM) : Fin 5 → M.Sym := ![M.blank, M.startSym, M.zero, M.one, M.sep]

theorem distinct (M : MultitapeTM) :
    M.blank ≠ M.startSym ∧ M.blank ≠ M.zero ∧ M.blank ≠ M.one ∧ M.blank ≠ M.sep ∧
    M.startSym ≠ M.zero ∧ M.startSym ≠ M.one ∧ M.startSym ≠ M.sep ∧
    M.zero ≠ M.one ∧ M.zero ≠ M.sep ∧ M.one ≠ M.sep := by
  have h := M.syms_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil] at h
  obtain ⟨⟨h1, h2, h3, h4, -⟩, ⟨h5, h6, h7, -⟩, ⟨h8, h9, -⟩, ⟨h10, -⟩, -, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

noncomputable def enc (M : MultitapeTM) {T : Type} (tag : M.Sym → T) (s : M.Sym) : Fin 5 ⊕ T :=
  if s = M.blank then .inl 0 else if s = M.startSym then .inl 1 else if s = M.zero then .inl 2
  else if s = M.one then .inl 3 else if s = M.sep then .inl 4 else .inr (tag s)

def dec (M : MultitapeTM) {T : Type} (untag : T → M.Sym) : Fin 5 ⊕ T → M.Sym
  | .inl i => core M i
  | .inr z => untag z

theorem dec_enc (M : MultitapeTM) {T : Type} (tag : M.Sym → T) (untag : T → M.Sym)
    (h : ∀ s, untag (tag s) = s) (s : M.Sym) : dec M untag (enc M tag s) = s := by
  unfold enc
  split_ifs with h1 h2 h3 h4 h5 <;> simp [dec, core, h, *]

theorem enc_core (M : MultitapeTM) {T : Type} (tag : M.Sym → T) (i : Fin 5) :
    enc M tag (core M i) = .inl i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := distinct M
  fin_cases i <;> simp [enc, core, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm]

theorem enc_start_iff (M : MultitapeTM) {T : Type} (tag : M.Sym → T) (s : M.Sym) :
    enc M tag s = .inl 1 ↔ s = M.startSym := by
  constructor
  · intro h
    unfold enc at h
    split_ifs at h <;> simp_all
  · intro h; subst h
    have := enc_core M tag 1
    simpa [core] using this

theorem dec_inl (M : MultitapeTM) {T : Type} (untag : T → M.Sym) (i : Fin 5) :
    dec M untag (.inl i) = core M i := rfl

/-- index-level tape contents -/
def tp (w : List (Fin 5)) : ℕ → Fin 5
  | 0 => 1
  | p + 1 => w.getD p 0

theorem tapeOf_core (M : MultitapeTM) (w : List (Fin 5)) :
    M.tapeOf (w.map (core M)) = fun p => core M (tp w p) := by
  funext p
  cases p with
  | zero => rfl
  | succ p =>
    show (w.map (core M)).getD p M.blank = core M (w.getD p 0)
    have : M.blank = core M 0 := rfl
    rw [this, List.getD_map]

theorem bitSym_core (M : MultitapeTM) (b : Bool) : M.bitSym b = core M (bitIdx b) := by
  cases b <;> rfl

theorem map_bitSym (M : MultitapeTM) (x : List Bool) :
    x.map M.bitSym = (x.map bitIdx).map (core M) := by
  simp [List.map_map, Function.comp_def, bitSym_core]


section Machine
variable (A S : MultitapeTM)

abbrev Sym := Fin 5 ⊕ (A.Sym ⊕ S.Sym)
abbrev St := A.K ⊕ (Unit ⊕ S.K)

noncomputable def encA : A.Sym → Sym A S := enc A Sum.inl
def decA : Sym A S → A.Sym := dec A (Sum.elim id (fun _ => A.blank))
noncomputable def encS : S.Sym → Sym A S := enc S Sum.inr
def decS : Sym A S → S.Sym := dec S (Sum.elim (fun _ => S.blank) id)

theorem decA_encA (s : A.Sym) : decA A S (encA A S s) = s :=
  dec_enc A _ _ (fun _ => rfl) s
theorem decS_encS (s : S.Sym) : decS A S (encS A S s) = s :=
  dec_enc S _ _ (fun _ => rfl) s

def tY : Fin (S.k + A.k) := ⟨S.k + 1, by have := A.two_le_k; omega⟩
def t0 : Fin (S.k + A.k) := ⟨0, by have := A.two_le_k; omega⟩

def aIdx (b : Fin (S.k + A.k)) : Option (Fin A.k) :=
  if b.val = 0 then some A.inTape
  else if h : S.k + 1 ≤ b.val then some ⟨b.val - S.k, by omega⟩ else none

def aT (j : Fin A.k) : Fin (S.k + A.k) :=
  if j.val = 0 then t0 A S else ⟨S.k + j.val, by omega⟩

def sT (i : Fin S.k) : Fin (S.k + A.k) := ⟨i.val, by have := A.two_le_k; omega⟩

def sanitize (a : Sym A S) (act : Sym A S × Move) : Sym A S × Move :=
  if a = .inl 1 then (.inl 1, if act.2 = .left then .stay else act.2)
  else (if act.1 = .inl 1 then a else act.1, act.2)

noncomputable def raw (q : St A S) (a : Fin (S.k + A.k) → Sym A S) :
    St A S × (Fin (S.k + A.k) → Sym A S × Move) :=
  match q with
  | .inl qa =>
    if qa = A.qHalt then (.inr (.inl ()), fun b => (a b, .stay)) else
    let r := A.δ qa (fun j => decA A S (a (aT A S j)))
    (.inl r.1, fun b => match aIdx A S b with
       | some j => (if b.val = 0 then a b else encA A S (r.2 j).1, (r.2 j).2)
       | none => (a b, .stay))
  | .inr (.inl _) =>
    if a (t0 A S) = .inl 1 ∧ a (tY A S) = .inl 1 then (.inr (.inr S.qStart), fun b => (a b, .stay))
    else (.inr (.inl ()), fun b => (a b, if b.val = 0 ∨ b = tY A S then .left else .stay))
  | .inr (.inr qs) =>
    if qs = S.qHalt then (.inr (.inr qs), fun b => (a b, .stay)) else
    let v := if a (tY A S) = .inl 1 then a (t0 A S) else a (tY A S)
    let r := S.δ qs (fun i => decS A S (if i.val = 0 then v else a (sT A S i)))
    let m := (r.2 S.inTape).2
    let atx := a (tY A S) = .inl 1
    let atsep := m = .right ∧ a (t0 A S) = .inl 4
    (.inr (.inr r.1), fun b =>
       if b.val = 0 then (a b, if atx then (if atsep then .stay else m) else .stay)
       else if b = tY A S then (a b, if atx then (if atsep then .right else .stay) else m)
       else if h : b.val < S.k then (encS A S (r.2 ⟨b.val, h⟩).1, (r.2 ⟨b.val, h⟩).2)
       else (a b, .stay))

theorem sanitize_fst_start (a : Sym A S) (act : Sym A S × Move) (h : a = .inl 1) :
    (sanitize A S a act).1 = .inl 1 ∧ (sanitize A S a act).2 ≠ .left := by
  unfold sanitize; rw [if_pos h]; constructor
  · rfl
  · split <;> simp_all

theorem sanitize_fst_ne (a : Sym A S) (act : Sym A S × Move) (h : a ≠ .inl 1) :
    (sanitize A S a act).1 ≠ .inl 1 := by
  unfold sanitize; rw [if_neg h]; dsimp only; split <;> simp_all

theorem sanitize_same (a : Sym A S) : sanitize A S a (a, .stay) = (a, .stay) := by
  unfold sanitize; split <;> simp_all

theorem raw_input (q : St A S) (a : Fin (S.k + A.k) → Sym A S) :
    ((raw A S q a).2 (t0 A S)).1 = a (t0 A S) := by
  unfold raw
  rcases q with qa | (u | qs)
  · dsimp only; split
    · rfl
    · dsimp only
      have : aIdx A S (t0 A S) = some A.inTape := by simp [aIdx, t0]
      rw [this]; simp [t0]
  · dsimp only; split <;> rfl
  · dsimp only; split
    · rfl
    · simp [t0]

theorem sanitize_keep (a : Sym A S) (m : Move) : (sanitize A S a (a, m)).1 = a := by
  unfold sanitize; split <;> simp_all

@[reducible] noncomputable def machine : MultitapeTM where
  Sym := Sym A S
  blank := .inl 0
  startSym := .inl 1
  zero := .inl 2
  one := .inl 3
  sep := .inl 4
  syms_distinct := by simp
  K := St A S
  qStart := .inl A.qStart
  qHalt := .inr (.inr S.qHalt)
  start_ne_halt := by simp
  k := S.k + A.k
  two_le_k := by have := S.two_le_k; omega
  δ := fun q a => ((raw A S q a).1, fun b => sanitize A S (a b) ((raw A S q a).2 b))
  start_preserved := fun q a i h => sanitize_fst_start A S _ _ h
  start_only_at_start := fun q a i h => sanitize_fst_ne A S _ _ h
  halt_fixed := by
    intro a
    simp only [raw, if_true]
    ext b
    · rfl
    · simp [sanitize_same]
    · simp [sanitize_same]
  input_readonly := by
    intro q a
    have h := raw_input A S q a
    show (sanitize A S (a (t0 A S)) ((raw A S q a).2 (t0 A S))).1 = a (t0 A S)
    have e : (raw A S q a).2 (t0 A S) = (a (t0 A S), ((raw A S q a).2 (t0 A S)).2) := by
      rw [← h]
    rw [e, sanitize_keep]

end Machine


/-! ### Generic step facts -/

def mv : Move → ℕ → ℕ
  | .left, h => h - 1
  | .stay, h => h
  | .right, h => h + 1

theorem Cfg_ext {M : MultitapeTM} {c d : M.Cfg} (h1 : c.state = d.state)
    (h2 : c.cells = d.cells) (h3 : c.head = d.head) : c = d := by
  cases c; cases d; simp_all

theorem step_state (M : MultitapeTM) (c : M.Cfg) :
    (M.step c).state = (M.δ c.state (fun i => c.cells i (c.head i))).1 := rfl

theorem step_cells (M : MultitapeTM) (c : M.Cfg) (i : Fin M.k) :
    (M.step c).cells i = Function.update (c.cells i) (c.head i)
      ((M.δ c.state (fun i => c.cells i (c.head i))).2 i).1 := rfl

theorem step_head (M : MultitapeTM) (c : M.Cfg) (i : Fin M.k) :
    (M.step c).head i = mv ((M.δ c.state (fun i => c.cells i (c.head i))).2 i).2 (c.head i) := by
  simp only [MultitapeTM.step]
  split <;> simp_all [mv]

theorem step_halt (M : MultitapeTM) (c : M.Cfg) (h : c.state = M.qHalt) : M.step c = c := by
  apply Cfg_ext
  · rw [step_state, h, M.halt_fixed]
  · funext i; rw [step_cells, h, M.halt_fixed]; simp
  · funext i; rw [step_head, h, M.halt_fixed]; rfl

theorem iterate_halt (M : MultitapeTM) (c : M.Cfg) (h : c.state = M.qHalt) (n : ℕ) :
    M.step^[n] c = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, step_halt M c h, ih]

theorem mv_le (m : Move) (h : ℕ) : mv m h ≤ h + 1 := by cases m <;> simp [mv] <;> omega

theorem head_le (M : MultitapeTM) (c : M.Cfg) (i : Fin M.k) (n : ℕ) :
    (M.step^[n] c).head i ≤ c.head i + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_head]
    have := mv_le (((M.δ (M.step^[n] c).state fun i => (M.step^[n] c).cells i ((M.step^[n] c).head i)).2 i).2) ((M.step^[n] c).head i)
    omega

theorem input_const (M : MultitapeTM) (c : M.Cfg) (n : ℕ) :
    (M.step^[n] c).cells M.inTape = c.cells M.inTape := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_cells]
    have h : ((M.δ (M.step^[n] c).state fun i => (M.step^[n] c).cells i ((M.step^[n] c).head i)).2
      M.inTape).1 = (M.step^[n] c).cells M.inTape ((M.step^[n] c).head M.inTape) := M.input_readonly _ _
    rw [h, Function.update_eq_self, ih]

section Sim
variable (A S : MultitapeTM)

theorem sanitize_valid {α : Type} (e : α → Sym A S) (st : α) (he : ∀ s, e s = .inl 1 ↔ s = st)
    (s w : α) (m : Move) (h1 : s = st → w = st ∧ m ≠ .left) (h2 : s ≠ st → w ≠ st) :
    sanitize A S (e s) (e w, m) = (e w, m) := by
  unfold sanitize
  by_cases hs : s = st
  · obtain ⟨hw, hm⟩ := h1 hs
    have e1 : e s = .inl 1 := (he s).2 hs
    have e2 : e w = .inl 1 := (he w).2 hw
    rw [e1, e2]; simp [hm]
  · have : e s ≠ .inl 1 := fun h => hs ((he s).1 h)
    have : e w ≠ .inl 1 := fun h => h2 hs ((he w).1 h)
    simp_all

theorem aIdx_aT (j : Fin A.k) : aIdx A S (aT A S j) = some j := by
  unfold aT aIdx
  by_cases hj : j.val = 0
  · simp only [hj, if_true, t0]
    congr 1; exact Fin.ext (by simp [MultitapeTM.inTape, hj])
  · have := S.two_le_k
    simp only [hj, if_false]
    rw [if_neg (by omega), dif_pos (by omega)]
    congr 1; exact Fin.ext (by simp)

theorem aIdx_zero (b : Fin (S.k + A.k)) (j : Fin A.k) (hb : aIdx A S b = some j)
    (h0 : (b : ℕ) = 0) : j = A.inTape := by
  unfold aIdx at hb
  rw [if_pos h0] at hb
  exact (Option.some.inj hb).symm

def repA (c : A.Cfg) : (machine A S).Cfg where
  state := .inl c.state
  cells := fun b => match aIdx A S b with
    | some j => fun p => encA A S (c.cells j p)
    | none => (machine A S).tapeOf []
  head := fun b => match aIdx A S b with
    | some j => c.head j
    | none => 0

theorem raw_inl (q : A.K) (hq : q ≠ A.qHalt) (a : Fin (S.k + A.k) → Sym A S) :
    raw A S (.inl q) a =
      (.inl (A.δ q (fun j => decA A S (a (aT A S j)))).1, fun b => match aIdx A S b with
       | some j => (if b.val = 0 then a b
           else encA A S ((A.δ q (fun j => decA A S (a (aT A S j)))).2 j).1,
           ((A.δ q (fun j => decA A S (a (aT A S j)))).2 j).2)
       | none => (a b, .stay)) := by
  simp [raw, hq]

theorem B_step_state (c : (machine A S).Cfg) :
    ((machine A S).step c).state = (raw A S c.state (fun i => c.cells i (c.head i))).1 := rfl

theorem B_step_cells (c : (machine A S).Cfg) (b : Fin (S.k + A.k)) :
    ((machine A S).step c).cells b = Function.update (c.cells b) (c.head b)
      (sanitize A S (c.cells b (c.head b)) ((raw A S c.state (fun i => c.cells i (c.head i))).2 b)).1 :=
  rfl

theorem B_step_head (c : (machine A S).Cfg) (b : Fin (S.k + A.k)) :
    ((machine A S).step c).head b =
      mv (sanitize A S (c.cells b (c.head b)) ((raw A S c.state (fun i => c.cells i (c.head i))).2 b)).2
        (c.head b) :=
  step_head (machine A S) c b

theorem stepA (c : A.Cfg) (hc : c.state ≠ A.qHalt) :
    (machine A S).step (repA A S c) = repA A S (A.step c) := by
  have hr : (fun j => decA A S ((repA A S c).cells (aT A S j) ((repA A S c).head (aT A S j)))) =
      fun j => c.cells j (c.head j) := by
    funext j; simp [repA, aIdx_aT, decA_encA]
  apply Cfg_ext
  · rw [B_step_state]
    show (raw A S (.inl c.state) _).1 = _
    rw [raw_inl A S c.state hc, hr]; rfl
  · funext b
    rw [B_step_cells]
    have hst : (repA A S c).state = .inl c.state := rfl
    rw [hst, raw_inl A S c.state hc]
    beta_reduce
    rw [hr]
    rcases hb : aIdx A S b with _ | j
    · simp only [repA, hb]
      rw [sanitize_same, Function.update_eq_self]
    · simp only [repA, hb]
      have hw : (if (b : ℕ) = 0 then encA A S (c.cells j (c.head j))
            else encA A S ((A.δ c.state fun j => c.cells j (c.head j)).2 j).1) =
          encA A S ((A.δ c.state fun j => c.cells j (c.head j)).2 j).1 := by
        split_ifs with h0
        · have hj := aIdx_zero A S b j hb h0
          subst hj
          rw [show ((A.δ c.state fun j => c.cells j (c.head j)).2 A.inTape).1 =
            c.cells A.inTape (c.head A.inTape) from A.input_readonly _ _]
        · rfl
      have hs := sanitize_valid A S (encA A S) A.startSym (fun s => enc_start_iff A Sum.inl s)
        (c.cells j (c.head j)) ((A.δ c.state fun j => c.cells j (c.head j)).2 j).1
        ((A.δ c.state fun j => c.cells j (c.head j)).2 j).2
        (fun h => A.start_preserved c.state (fun j => c.cells j (c.head j)) j h)
        (fun h => A.start_only_at_start c.state (fun j => c.cells j (c.head j)) j h)
      rw [hw, hs]
      funext p
      show _ = encA A S (Function.update (c.cells j) (c.head j) _ p)
      by_cases hp : p = c.head j
      · subst hp; simp
      · simp [Function.update, hp]
  · funext b
    rw [B_step_head]
    have hst : (repA A S c).state = .inl c.state := rfl
    rw [hst, raw_inl A S c.state hc]
    beta_reduce
    rw [hr]
    rcases hb : aIdx A S b with _ | j
    · simp only [repA, hb]
      rw [sanitize_same]; rfl
    · simp only [repA, hb]
      have hw : (if (b : ℕ) = 0 then encA A S (c.cells j (c.head j))
            else encA A S ((A.δ c.state fun j => c.cells j (c.head j)).2 j).1) =
          encA A S ((A.δ c.state fun j => c.cells j (c.head j)).2 j).1 := by
        split_ifs with h0
        · have hj := aIdx_zero A S b j hb h0
          subst hj
          rw [show ((A.δ c.state fun j => c.cells j (c.head j)).2 A.inTape).1 =
            c.cells A.inTape (c.head A.inTape) from A.input_readonly _ _]
        · rfl
      have hs := sanitize_valid A S (encA A S) A.startSym (fun s => enc_start_iff A Sum.inl s)
        (c.cells j (c.head j)) ((A.δ c.state fun j => c.cells j (c.head j)).2 j).1
        ((A.δ c.state fun j => c.cells j (c.head j)).2 j).2
        (fun h => A.start_preserved c.state (fun j => c.cells j (c.head j)) j h)
        (fun h => A.start_only_at_start c.state (fun j => c.cells j (c.head j)) j h)
      rw [hw, hs]
      exact (step_head A c j).symm

theorem iterA (c : A.Cfg) (t : ℕ) (h : ∀ t' < t, (A.step^[t'] c).state ≠ A.qHalt) :
    (machine A S).step^[t] (repA A S c) = repA A S (A.step^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (fun t' ht' => h t' (by omega)),
      stepA A S _ (h t (by omega)), ← Function.iterate_succ_apply' A.step]

theorem B_tapeOf (w : List (Fin 5)) :
    (machine A S).tapeOf (w.map Sum.inl) = fun p => Sum.inl (tp w p) := by
  funext p
  cases p with
  | zero => rfl
  | succ p =>
    show (w.map Sum.inl).getD p (Sum.inl 0) = Sum.inl (w.getD p 0)
    rw [List.getD_map]

theorem core_machine : core (machine A S) = Sum.inl := by
  funext i; fin_cases i <;> rfl

theorem encA_tapeOf (w : List (Fin 5)) :
    (fun p => encA A S (A.tapeOf (w.map (core A)) p)) = (machine A S).tapeOf (w.map Sum.inl) := by
  rw [B_tapeOf, tapeOf_core]; funext p; exact enc_core A _ _

theorem encS_tapeOf (w : List (Fin 5)) :
    (fun p => encS A S (S.tapeOf (w.map (core S)) p)) = (machine A S).tapeOf (w.map Sum.inl) := by
  rw [B_tapeOf, tapeOf_core]; funext p; exact enc_core S _ _

theorem input_word (M : MultitapeTM) (x y : List Bool) :
    x.map M.bitSym ++ M.sep :: y.map M.bitSym = (x.map bitIdx ++ 4 :: y.map bitIdx).map (core M) := by
  simp [map_bitSym]; rfl

theorem initA (x : List Bool) :
    (machine A S).initCfg x [] = repA A S (A.initCfg x []) := by
  apply Cfg_ext
  · rfl
  · funext b
    simp only [MultitapeTM.initCfg, repA]
    rcases hb : aIdx A S b with _ | j
    · have hb0 : b ≠ (machine A S).inTape := by
        intro h; subst h; simp [aIdx, MultitapeTM.inTape] at hb
      simp only [hb0, if_false]
    · by_cases h0 : (b : ℕ) = 0
      · have hj := aIdx_zero A S b j hb h0
        subst hj
        have hb' : b = (machine A S).inTape := Fin.ext h0
        simp only [hb', if_true]
        have e1 := input_word (machine A S) x []
        have e2 := input_word A x []
        rw [e1, e2, core_machine, ← encA_tapeOf]
      · have hb0 : b ≠ (machine A S).inTape := fun h => h0 (by rw [h]; rfl)
        have hj : j ≠ A.inTape := by
          intro hj; subst hj
          unfold aIdx at hb; rw [if_neg h0] at hb
          split_ifs at hb with h1
          have := congrArg (fun o => Option.map Fin.val o) hb
          simp [MultitapeTM.inTape] at this; omega
        simp only [hb0, hj, if_false]
        have := encA_tapeOf A S []
        simpa using this.symm
  · funext b
    simp only [MultitapeTM.initCfg, repA]
    rcases aIdx A S b with _ | j <;> rfl

/-! ### Rewind phase -/

theorem tp_one (w : List (Fin 5)) (hw : (1 : Fin 5) ∉ w) (p : ℕ) : tp w p = 1 ↔ p = 0 := by
  cases p with
  | zero => simp [tp]
  | succ p =>
    simp only [tp, Nat.succ_ne_zero, iff_false]
    intro h
    rcases Nat.lt_or_ge p w.length with hp | hp
    · rw [List.getD_eq_getElem _ _ hp] at h
      exact hw (h ▸ List.getElem_mem hp)
    · rw [List.getD_eq_default _ _ hp] at h
      exact absurd h (by decide)

theorem mv_sanitize (a a' : Sym A S) (m : Move) (pos : ℕ)
    (h : a = .inl 1 → m = .left → pos = 0) :
    mv (sanitize A S a (a', m)).2 pos = mv m pos := by
  unfold sanitize
  by_cases ha : a = .inl 1
  · rw [if_pos ha]
    by_cases hm : m = .left
    · subst hm; simp [mv, h ha rfl]
    · simp [hm]
  · rw [if_neg ha]

def rewCfg (g : (machine A S).Cfg) (h0 hY : ℕ) : (machine A S).Cfg where
  state := .inr (.inl ())
  cells := g.cells
  head := fun b => if b = t0 A S then h0 else if b = tY A S then hY else g.head b

def startCfg (g : (machine A S).Cfg) : (machine A S).Cfg where
  state := .inr (.inr S.qStart)
  cells := g.cells
  head := fun b => if b = t0 A S then 0 else if b = tY A S then 0 else g.head b

theorem t0_ne_tY : t0 A S ≠ tY A S := by
  intro h; have := congrArg Fin.val h; simp [t0, tY] at this

theorem rew_step (g : (machine A S).Cfg) (wx wy : List (Fin 5)) (hx : (1 : Fin 5) ∉ wx)
    (hy : (1 : Fin 5) ∉ wy) (hg0 : g.cells (t0 A S) = (machine A S).tapeOf (wx.map Sum.inl))
    (hgY : g.cells (tY A S) = (machine A S).tapeOf (wy.map Sum.inl)) (h0 hY : ℕ) :
    (machine A S).step (rewCfg A S g h0 hY) =
      if h0 = 0 ∧ hY = 0 then startCfg A S g else rewCfg A S g (h0 - 1) (hY - 1) := by
  have r0 : (rewCfg A S g h0 hY).cells (t0 A S) ((rewCfg A S g h0 hY).head (t0 A S)) =
      Sum.inl (tp wx h0) := by
    have : (rewCfg A S g h0 hY).head (t0 A S) = h0 := by simp only [rewCfg, if_true]
    rw [this]; show g.cells (t0 A S) h0 = _; rw [hg0, B_tapeOf]
  have rY : (rewCfg A S g h0 hY).cells (tY A S) ((rewCfg A S g h0 hY).head (tY A S)) =
      Sum.inl (tp wy hY) := by
    have : (rewCfg A S g h0 hY).head (tY A S) = hY := by
      simp only [rewCfg, if_neg (t0_ne_tY A S).symm, if_true]
    rw [this]; show g.cells (tY A S) hY = _; rw [hgY, B_tapeOf]
  have hraw : ∀ a : Fin (S.k + A.k) → Sym A S, raw A S (.inr (.inl ())) a =
      if a (t0 A S) = .inl 1 ∧ a (tY A S) = .inl 1 then (.inr (.inr S.qStart), fun b => (a b, .stay))
      else (.inr (.inl ()), fun b => (a b, if b.val = 0 ∨ b = tY A S then .left else .stay)) := by
    intro a; rfl
  have hcond : ((rewCfg A S g h0 hY).cells (t0 A S) ((rewCfg A S g h0 hY).head (t0 A S)) = .inl 1 ∧
      (rewCfg A S g h0 hY).cells (tY A S) ((rewCfg A S g h0 hY).head (tY A S)) = .inl 1) ↔
      (h0 = 0 ∧ hY = 0) := by
    rw [r0, rY]; simp [tp_one wx hx, tp_one wy hy]
  have hst : (rewCfg A S g h0 hY).state = .inr (.inl ()) := rfl
  apply Cfg_ext
  · rw [B_step_state, hst, hraw]
    by_cases hc : h0 = 0 ∧ hY = 0
    · rw [if_pos (hcond.2 hc), if_pos hc]; rfl
    · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc]; rfl
  · funext b
    rw [B_step_cells, hst, hraw]
    have : (if h0 = 0 ∧ hY = 0 then startCfg A S g else rewCfg A S g (h0 - 1) (hY - 1)).cells = g.cells := by
      split <;> rfl
    rw [this]
    split <;> (rw [sanitize_keep, Function.update_eq_self]; rfl)
  · funext b
    rw [B_step_head, hst, hraw]
    by_cases hc : h0 = 0 ∧ hY = 0
    · rw [if_pos (hcond.2 hc), if_pos hc]
      dsimp only
      rw [sanitize_same]
      obtain ⟨rfl, rfl⟩ := hc
      simp only [rewCfg, startCfg, mv]
    · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc]
      dsimp only
      by_cases hb0 : b = t0 A S
      · subst hb0
        rw [mv_sanitize A S _ _ _ _ (fun h _ => by
          rw [r0] at h; have := (tp_one wx hx h0).1 (Sum.inl.inj h)
          simp only [rewCfg, if_true]; exact this)]
        simp [rewCfg, t0, mv]
      · by_cases hbY : b = tY A S
        · subst hbY
          rw [mv_sanitize A S _ _ _ _ (fun h _ => by
            rw [rY] at h; have := (tp_one wy hy hY).1 (Sum.inl.inj h)
            simp only [rewCfg, if_neg (t0_ne_tY A S).symm, if_true]; exact this)]
          simp [rewCfg, mv, (t0_ne_tY A S).symm]
        · have hv : ¬ ((b : ℕ) = 0 ∨ b = tY A S) := by
            rintro (h | h)
            · exact hb0 (Fin.ext h)
            · exact hbY h
          rw [if_neg hv, mv_sanitize A S _ _ _ _ (fun _ h => by cases h)]
          simp [rewCfg, mv, hb0, hbY]

theorem rew_iter (g : (machine A S).Cfg) (wx wy : List (Fin 5)) (hx : (1 : Fin 5) ∉ wx)
    (hy : (1 : Fin 5) ∉ wy) (hg0 : g.cells (t0 A S) = (machine A S).tapeOf (wx.map Sum.inl))
    (hgY : g.cells (tY A S) = (machine A S).tapeOf (wy.map Sum.inl)) :
    ∀ n h0 hY, max h0 hY = n →
      (machine A S).step^[n + 1] (rewCfg A S g h0 hY) = startCfg A S g := by
  intro n
  induction n with
  | zero =>
    intro h0 hY hn
    have h0' : h0 = 0 := by omega
    have hY' : hY = 0 := by omega
    rw [Function.iterate_one, rew_step A S g wx wy hx hy hg0 hgY, if_pos ⟨h0', hY'⟩]
  | succ n ih =>
    intro h0 hY hn
    rw [Function.iterate_succ_apply, rew_step A S g wx wy hx hy hg0 hgY,
      if_neg (by omega)]
    exact ih _ _ (by omega)

theorem haltA_step (g : (machine A S).Cfg) (hg : g.state = .inl A.qHalt) :
    (machine A S).step g = rewCfg A S g (g.head (t0 A S)) (g.head (tY A S)) := by
  have hraw : ∀ a : Fin (S.k + A.k) → Sym A S, raw A S (.inl A.qHalt) a =
      (.inr (.inl ()), fun b => (a b, .stay)) := by
    intro a; simp [raw]
  apply Cfg_ext
  · rw [B_step_state, hg, hraw]; rfl
  · funext b; rw [B_step_cells, hg, hraw]; dsimp only
    rw [sanitize_same, Function.update_eq_self]; rfl
  · funext b; rw [B_step_head, hg, hraw]; dsimp only
    rw [sanitize_same]
    simp only [rewCfg, mv]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rfl

/-! ### Index-level facts about the virtual input tape -/

@[simp] theorem tp_zero (w : List (Fin 5)) : tp w 0 = 1 := rfl

theorem V1 (ys : List (Fin 5)) (hy : (1 : Fin 5) ∉ ys) (h L : ℕ) :
    tp ys (h - L) = 1 ↔ h ≤ L := by
  rw [tp_one ys hy]; omega

theorem V2 (xs ys : List (Fin 5)) (h : ℕ) (hh : h ≤ xs.length + 1) :
    tp (xs ++ [4]) h = tp (xs ++ 4 :: ys) h := by
  cases h with
  | zero => rfl
  | succ p =>
    simp only [tp]
    rcases Nat.lt_or_ge p xs.length with hp | hp
    · rw [List.getD_append _ _ _ _ hp, List.getD_append _ _ _ _ hp]
    · have : p = xs.length := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (le_refl _), List.getD_append_right _ _ _ _ (le_refl _)]
      simp

theorem V3 (xs ys : List (Fin 5)) (h : ℕ) (hh : xs.length + 1 < h) :
    tp ys (h - (xs.length + 1)) = tp (xs ++ 4 :: ys) h := by
  obtain ⟨p, rfl⟩ : ∃ p, h = p + 1 := ⟨h - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, p - xs.length = r + 1 := ⟨p - xs.length - 1, by omega⟩
  have e : p + 1 - (xs.length + 1) = r + 1 := by omega
  rw [e]
  simp only [tp]
  rw [List.getD_append_right _ _ _ _ (by omega), hr, List.getD_cons_succ]

theorem V4 (xs : List (Fin 5)) (hx : (4 : Fin 5) ∉ xs) (h : ℕ) (hh : h ≤ xs.length + 1) :
    tp (xs ++ [4]) h = 4 ↔ h = xs.length + 1 := by
  cases h with
  | zero => simp [tp]
  | succ p =>
    simp only [tp]
    rcases Nat.lt_or_ge p xs.length with hp | hp
    · rw [List.getD_append _ _ _ _ hp, List.getD_eq_getElem _ _ hp]
      constructor
      · intro h; exact absurd (h ▸ List.getElem_mem hp) hx
      · intro h; omega
    · have : p = xs.length := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (le_refl _)]
      simp

theorem VR (xs ys : List (Fin 5)) (hy : (1 : Fin 5) ∉ ys) (h : ℕ) :
    (if tp ys (h - (xs.length + 1)) = 1 then tp (xs ++ [4]) (min h (xs.length + 1))
      else tp ys (h - (xs.length + 1))) = tp (xs ++ 4 :: ys) h := by
  by_cases hh : h ≤ xs.length + 1
  · rw [if_pos ((V1 ys hy _ _).2 hh), min_eq_left hh, V2 xs ys h hh]
  · rw [if_neg (fun e => hh ((V1 ys hy _ _).1 e)), V3 xs ys h (by omega)]

theorem H0 (m : Move) (h L : ℕ) :
    mv (if h ≤ L then (if m = .right ∧ h = L then .stay else m) else .stay) (min h L) =
      min (mv m h) L := by
  cases m <;> by_cases h1 : h ≤ L <;> by_cases h2 : h = L <;> simp [mv, h1, h2] <;> omega

theorem H1 (m : Move) (h L : ℕ) :
    mv (if h ≤ L then (if m = .right ∧ h = L then .right else .stay) else m) (h - L) =
      mv m h - L := by
  cases m <;> by_cases h1 : h ≤ L <;> by_cases h2 : h = L <;> simp [mv, h1, h2] <;> omega

def repS (g : (machine A S).Cfg) (L : ℕ) (c : S.Cfg) : (machine A S).Cfg where
  state := .inr (.inr c.state)
  cells := fun b => if h : (b : ℕ) ≠ 0 ∧ (b : ℕ) < S.k then fun p => encS A S (c.cells ⟨b, h.2⟩ p)
    else g.cells b
  head := fun b => if (b : ℕ) = 0 then min (c.head S.inTape) L
    else if b = tY A S then c.head S.inTape - L
    else if h : (b : ℕ) < S.k then c.head ⟨b, h⟩ else g.head b

theorem raw_S (q : S.K) (hq : q ≠ S.qHalt) (a : Fin (S.k + A.k) → Sym A S) :
    raw A S (.inr (.inr q)) a =
    (let v := if a (tY A S) = .inl 1 then a (t0 A S) else a (tY A S)
    let r := S.δ q (fun i => decS A S (if i.val = 0 then v else a (sT A S i)))
    let m := (r.2 S.inTape).2
    let atx := a (tY A S) = .inl 1
    let atsep := m = .right ∧ a (t0 A S) = .inl 4
    (.inr (.inr r.1), fun b =>
       if b.val = 0 then (a b, if atx then (if atsep then .stay else m) else .stay)
       else if b = tY A S then (a b, if atx then (if atsep then .right else .stay) else m)
       else if h : b.val < S.k then (encS A S (r.2 ⟨b.val, h⟩).1, (r.2 ⟨b.val, h⟩).2)
       else (a b, .stay))) := by
  simp only [raw, if_neg hq]

theorem tY_val : (tY A S : ℕ) = S.k + 1 := rfl

theorem stepS (xs ys : List (Fin 5)) (hx1 : (1 : Fin 5) ∉ xs) (hx4 : (4 : Fin 5) ∉ xs)
    (hy : (1 : Fin 5) ∉ ys) (g : (machine A S).Cfg)
    (hg0 : g.cells (t0 A S) = (machine A S).tapeOf ((xs ++ [4]).map Sum.inl))
    (hgY : g.cells (tY A S) = (machine A S).tapeOf (ys.map Sum.inl))
    (c : S.Cfg) (hc0 : c.cells S.inTape = S.tapeOf ((xs ++ 4 :: ys).map (core S)))
    (hcs : c.state ≠ S.qHalt) :
    (machine A S).step (repS A S g (xs.length + 1) c) = repS A S g (xs.length + 1) (S.step c) := by
  set L := xs.length + 1 with hL
  set h := c.head S.inTape with hh
  have a0 : (repS A S g L c).cells (t0 A S) ((repS A S g L c).head (t0 A S)) =
      Sum.inl (tp (xs ++ [4]) (min h L)) := by
    simp only [repS, t0, ne_eq, not_true_eq_false, false_and, dite_false, if_true]
    rw [show (⟨0, _⟩ : Fin (S.k + A.k)) = t0 A S from rfl, hg0, B_tapeOf]
  have aY : (repS A S g L c).cells (tY A S) ((repS A S g L c).head (tY A S)) =
      Sum.inl (tp ys (h - L)) := by
    have h1 : ¬ ((tY A S : ℕ) ≠ 0 ∧ (tY A S : ℕ) < S.k) := by rw [tY_val]; omega
    have h2 : (tY A S : ℕ) ≠ 0 := by rw [tY_val]; omega
    simp only [repS, h1, h2, dite_false, if_false, if_true]
    rw [hgY, B_tapeOf]
  have aS : ∀ i : Fin S.k, (i : ℕ) ≠ 0 →
      (repS A S g L c).cells (sT A S i) ((repS A S g L c).head (sT A S i)) =
        encS A S (c.cells i (c.head i)) := by
    intro i hi
    have h1 : ((sT A S i : ℕ) ≠ 0 ∧ (sT A S i : ℕ) < S.k) := ⟨hi, i.2⟩
    have h3 : sT A S i ≠ tY A S := by
      intro e; have := congrArg Fin.val e; simp [sT, tY_val] at this; omega
    simp only [repS, h1, hi, h3, dite_true, if_false, ne_eq, not_false_eq_true, and_self]
    rfl
  have hrS : (fun i : Fin S.k => decS A S (if (i : ℕ) = 0 then
      (if (repS A S g L c).cells (tY A S) ((repS A S g L c).head (tY A S)) = .inl 1 then
        (repS A S g L c).cells (t0 A S) ((repS A S g L c).head (t0 A S))
        else (repS A S g L c).cells (tY A S) ((repS A S g L c).head (tY A S)))
      else (repS A S g L c).cells (sT A S i) ((repS A S g L c).head (sT A S i)))) =
      fun i => c.cells i (c.head i) := by
    funext i
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = S.inTape := Fin.ext hi
      subst hi'
      rw [if_pos hi, a0, aY]
      have := VR xs ys hy h
      rw [← hL] at this
      have e : (if (Sum.inl (tp ys (h - L)) : Sym A S) = Sum.inl 1 then
          (Sum.inl (tp (xs ++ [4]) (min h L)) : Sym A S) else Sum.inl (tp ys (h - L))) =
          Sum.inl (tp (xs ++ 4 :: ys) h) := by
        rw [← this]; by_cases e1 : tp ys (h - L) = 1 <;> simp [e1]
      rw [e, hc0, tapeOf_core]
      rfl
    · rw [if_neg hi, aS i hi, decS_encS]
  have hst : (repS A S g L c).state = .inr (.inr c.state) := rfl
  apply Cfg_ext
  · rw [B_step_state, hst, raw_S A S c.state hcs]
    dsimp only
    rw [hrS]; rfl
  · funext b
    rw [B_step_cells, hst, raw_S A S c.state hcs]
    dsimp only
    rw [hrS]
    by_cases hb0 : (b : ℕ) = 0
    · rw [if_pos hb0, sanitize_keep, Function.update_eq_self]
      simp [repS, hb0]
    rw [if_neg hb0]
    by_cases hbY : b = tY A S
    · rw [if_pos hbY, sanitize_keep, Function.update_eq_self]
      subst hbY
      have h1 : ¬ ((tY A S : ℕ) ≠ 0 ∧ (tY A S : ℕ) < S.k) := by rw [tY_val]; omega
      simp only [repS, h1, dite_false]
    rw [if_neg hbY]
    by_cases hk : (b : ℕ) < S.k
    · rw [dif_pos hk]
      set i : Fin S.k := ⟨b, hk⟩ with hi
      have e1 : (repS A S g L c).cells b = fun p => encS A S (c.cells i p) := by
        simp [repS, hb0, hk, hi]
      have e2 : (repS A S g L c).head b = c.head i := by
        simp [repS, hb0, hbY, hk, hi]
      have e3 : (repS A S g L (S.step c)).cells b = fun p => encS A S ((S.step c).cells i p) := by
        simp [repS, hb0, hk, hi]
      rw [e1, e2, e3]
      have hs := sanitize_valid A S (encS A S) S.startSym (fun s => enc_start_iff S Sum.inr s)
        (c.cells i (c.head i)) ((S.δ c.state fun i => c.cells i (c.head i)).2 i).1
        ((S.δ c.state fun i => c.cells i (c.head i)).2 i).2
        (fun h => S.start_preserved c.state (fun i => c.cells i (c.head i)) i h)
        (fun h => S.start_only_at_start c.state (fun i => c.cells i (c.head i)) i h)
      dsimp only
      rw [hs]
      funext p
      show _ = encS A S (Function.update (c.cells i) (c.head i) _ p)
      by_cases hp : p = c.head i
      · subst hp; simp
      · simp [Function.update, hp]
    · rw [dif_neg hk, sanitize_same, Function.update_eq_self]
      simp [repS, hb0, hk]
  · funext b
    rw [B_step_head, hst, raw_S A S c.state hcs]
    dsimp only
    rw [hrS, a0, aY]
    set m := ((S.δ c.state fun i => c.cells i (c.head i)).2 S.inTape).2 with hm
    have hmS : (S.step c).head S.inTape = mv m h := step_head S c S.inTape
    have hx1' : (1 : Fin 5) ∉ xs ++ [4] := by simp [hx1]
    by_cases hb0 : (b : ℕ) = 0
    · have hbt : b = t0 A S := Fin.ext hb0
      subst hbt
      rw [if_pos hb0, a0]
      rw [mv_sanitize A S _ _ _ _ (fun e _ => by
        have : (repS A S g L c).head (t0 A S) = min h L := by simp [repS, t0]; rfl
        rw [this]; exact (tp_one _ hx1' _).1 (Sum.inl.inj e))]
      have hhd : (repS A S g L c).head (t0 A S) = min h L := by simp [repS, t0]; rfl
      have hhd' : (repS A S g L (S.step c)).head (t0 A S) = min (mv m h) L := by
        simp [repS, t0, hmS]
      rw [hhd, hhd']
      have e : (if (Sum.inl (tp ys (h - L)) : Sym A S) = Sum.inl 1 then
          (if m = Move.right ∧ (Sum.inl (tp (xs ++ [4]) (min h L)) : Sym A S) = Sum.inl 4
            then Move.stay else m) else Move.stay) =
          (if h ≤ L then (if m = .right ∧ h = L then .stay else m) else .stay) := by
        by_cases hle : h ≤ L
        · have := V4 xs hx4 h hle
          rw [← hL] at this
          simp [(V1 ys hy h L).2 hle, hle, min_eq_left hle, this, tp_zero]
        · have : tp ys (h - L) ≠ 1 := fun e => hle ((V1 ys hy h L).1 e)
          simp [this, hle]
      rw [e, H0]
    rw [if_neg hb0]
    by_cases hbY : b = tY A S
    · subst hbY
      rw [if_pos rfl, aY]
      have hY0 : (tY A S : ℕ) ≠ 0 := by rw [tY_val]; omega
      have hhd : (repS A S g L c).head (tY A S) = h - L := by simp [repS, hY0]; rfl
      have hhd' : (repS A S g L (S.step c)).head (tY A S) = mv m h - L := by
        simp [repS, hY0, hmS]
      rw [mv_sanitize A S _ _ _ _ (fun e _ => by
        rw [hhd]; exact (tp_one _ hy _).1 (Sum.inl.inj e))]
      rw [hhd, hhd']
      have e : (if (Sum.inl (tp ys (h - L)) : Sym A S) = Sum.inl 1 then
          (if m = Move.right ∧ (Sum.inl (tp (xs ++ [4]) (min h L)) : Sym A S) = Sum.inl 4
            then Move.right else Move.stay) else m) =
          (if h ≤ L then (if m = .right ∧ h = L then .right else .stay) else m) := by
        by_cases hle : h ≤ L
        · have := V4 xs hx4 h hle
          rw [← hL] at this
          simp [(V1 ys hy h L).2 hle, hle, min_eq_left hle, this, tp_zero]
        · have : tp ys (h - L) ≠ 1 := fun e => hle ((V1 ys hy h L).1 e)
          simp [this, hle]
      rw [e, H1]
    rw [if_neg hbY]
    by_cases hk : (b : ℕ) < S.k
    · rw [dif_pos hk]
      set i : Fin S.k := ⟨b, hk⟩ with hi
      have e1 : (repS A S g L c).cells b = fun p => encS A S (c.cells i p) := by
        simp [repS, hb0, hk, hi]
      have e2 : (repS A S g L c).head b = c.head i := by
        simp [repS, hb0, hbY, hk, hi]
      have e3 : (repS A S g L (S.step c)).head b = (S.step c).head i := by
        simp [repS, hb0, hbY, hk, hi]
      rw [e1, e2, e3]
      have hs := sanitize_valid A S (encS A S) S.startSym (fun s => enc_start_iff S Sum.inr s)
        (c.cells i (c.head i)) ((S.δ c.state fun i => c.cells i (c.head i)).2 i).1
        ((S.δ c.state fun i => c.cells i (c.head i)).2 i).2
        (fun h => S.start_preserved c.state (fun i => c.cells i (c.head i)) i h)
        (fun h => S.start_only_at_start c.state (fun i => c.cells i (c.head i)) i h)
      dsimp only
      rw [hs]
      exact (step_head S c i).symm
    · rw [dif_neg hk, sanitize_same]
      simp [repS, hb0, hbY, hk, mv]

theorem iterS (xs ys : List (Fin 5)) (hx1 : (1 : Fin 5) ∉ xs) (hx4 : (4 : Fin 5) ∉ xs)
    (hy : (1 : Fin 5) ∉ ys) (g : (machine A S).Cfg)
    (hg0 : g.cells (t0 A S) = (machine A S).tapeOf ((xs ++ [4]).map Sum.inl))
    (hgY : g.cells (tY A S) = (machine A S).tapeOf (ys.map Sum.inl))
    (c : S.Cfg) (hc0 : c.cells S.inTape = S.tapeOf ((xs ++ 4 :: ys).map (core S)))
    (t : ℕ) (h : ∀ t' < t, (S.step^[t'] c).state ≠ S.qHalt) :
    (machine A S).step^[t] (repS A S g (xs.length + 1) c) =
      repS A S g (xs.length + 1) (S.step^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (fun t' ht' => h t' (by omega)),
      stepS A S xs ys hx1 hx4 hy g hg0 hgY _ (by rw [input_const]; exact hc0) (h t (by omega)),
      ← Function.iterate_succ_apply' S.step]

theorem aIdx_tY : aIdx A S (tY A S) = some A.outTape := by
  have := S.two_le_k
  unfold aIdx
  rw [if_neg (by rw [tY_val]; omega), dif_pos (by rw [tY_val])]
  congr 1; exact Fin.ext (by simp [tY_val, MultitapeTM.outTape])

theorem aIdx_low (b : Fin (S.k + A.k)) (h1 : (b : ℕ) ≠ 0) (h2 : (b : ℕ) < S.k) :
    aIdx A S b = none := by
  unfold aIdx; rw [if_neg h1, dif_neg (by omega)]

theorem bitIdx_ne (l : List Bool) :
    (1 : Fin 5) ∉ l.map bitIdx ∧ (4 : Fin 5) ∉ l.map bitIdx := by
  constructor <;> (simp only [List.mem_map, not_exists, not_and]; intro b _; cases b <;> decide)

theorem start_eq (x y : List Bool) (cAn : A.Cfg)
    (hin : cAn.cells A.inTape = A.tapeOf ((x.map bitIdx ++ 4 :: []).map (core A))) :
    startCfg A S (repA A S cAn) = repS A S (repA A S cAn) ((x.map bitIdx).length + 1) (S.initCfg x y) := by
  apply Cfg_ext
  · rfl
  · funext b
    simp only [startCfg, repS]
    split_ifs with hb
    · simp only [repA, aIdx_low A S b hb.1 hb.2]
      have hne : (⟨b, hb.2⟩ : Fin S.k) ≠ S.inTape := by
        intro e; have := congrArg Fin.val e; simp [MultitapeTM.inTape] at this; exact hb.1 this
      simp only [MultitapeTM.initCfg, hne, if_false]
      have := encS_tapeOf A S []
      simpa using this.symm
    · rfl
  · funext b
    simp only [startCfg, repS]
    by_cases hb0 : (b : ℕ) = 0
    · have : b = t0 A S := Fin.ext hb0
      simp [this, t0, MultitapeTM.initCfg]
    · have hbt : b ≠ t0 A S := fun e => hb0 (by rw [e]; rfl)
      by_cases hbY : b = tY A S
      · simp [hbY, (t0_ne_tY A S).symm, tY_val, MultitapeTM.initCfg]
      · simp only [hbt, hbY, hb0, if_false]
        split_ifs with hk
        · simp [repA, aIdx_low A S b hb0 hk, MultitapeTM.initCfg]
        · rfl

end Sim

end CKI

open CKI IntMul in
theorem solution (A S : IntMul.MultitapeTM) :
    ∃ B : IntMul.MultitapeTM, ∃ c : ℝ, 0 < c ∧
      ∀ (x y z : List Bool) (t₁ t₂ : ℝ),
        BitDFT.Computes A x y t₁ →
        (∃ t : ℕ, (t : ℝ) ≤ t₂ ∧ S.HaltsWithOutput x y t z) →
        BitDFT.Computes B x z (c * (t₁ + t₂ + (x.length : ℝ) + 1)) := by
  refine ⟨machine A S, 2, by norm_num, ?_⟩
  rintro x y z t₁ t₂ ⟨tA, htA, hA1, hA2⟩ ⟨tS, htS, hS1, hS2⟩
  -- first halting time of A
  have hexA : ∃ t, (A.step^[t] (A.initCfg x [])).state = A.qHalt := ⟨tA, hA1⟩
  set n := Nat.find hexA with hn_def
  have hn : (A.step^[n] (A.initCfg x [])).state = A.qHalt := Nat.find_spec hexA
  have hnmin : ∀ t' < n, (A.step^[t'] (A.initCfg x [])).state ≠ A.qHalt :=
    fun t' h => Nat.find_min hexA h
  have hnle : n ≤ tA := Nat.find_min' hexA hA1
  set cAn := A.step^[n] (A.initCfg x []) with hcAn
  have hAeq : A.step^[tA] (A.initCfg x []) = cAn := by
    rw [show tA = (tA - n) + n by omega, Function.iterate_add_apply, iterate_halt A _ hn]
  -- first halting time of S
  have hexS : ∃ t, (S.step^[t] (S.initCfg x y)).state = S.qHalt := ⟨tS, hS1⟩
  set m := Nat.find hexS with hm_def
  have hm : (S.step^[m] (S.initCfg x y)).state = S.qHalt := Nat.find_spec hexS
  have hmmin : ∀ t' < m, (S.step^[t'] (S.initCfg x y)).state ≠ S.qHalt :=
    fun t' h => Nat.find_min hexS h
  have hmle : m ≤ tS := Nat.find_min' hexS hS1
  have hSeq : S.step^[tS] (S.initCfg x y) = S.step^[m] (S.initCfg x y) := by
    rw [show tS = (tS - m) + m by omega, Function.iterate_add_apply, iterate_halt S _ hm]
  -- words
  set xs := x.map bitIdx with hxs
  set ys := y.map bitIdx with hys
  obtain ⟨hx1, hx4⟩ : (1 : Fin 5) ∉ xs ∧ (4 : Fin 5) ∉ xs := bitIdx_ne x
  obtain ⟨hy1, -⟩ : (1 : Fin 5) ∉ ys ∧ (4 : Fin 5) ∉ ys := bitIdx_ne y
  have hx1' : (1 : Fin 5) ∉ xs ++ [4] := by
    rw [List.mem_append, not_or]; exact ⟨hx1, by decide⟩
  have hinA : cAn.cells A.inTape = A.tapeOf ((xs ++ 4 :: []).map (core A)) := by
    rw [hcAn, input_const]
    simp only [MultitapeTM.initCfg, if_true]
    rw [input_word]; rfl
  set g := repA A S cAn with hg
  have hg0 : g.cells (t0 A S) = (machine A S).tapeOf ((xs ++ [4]).map Sum.inl) := by
    have : aIdx A S (t0 A S) = some A.inTape := by simp [aIdx, t0]
    simp only [hg, repA, this]
    rw [hinA, encA_tapeOf]
  have hgY : g.cells (tY A S) = (machine A S).tapeOf (ys.map Sum.inl) := by
    simp only [hg, repA, aIdx_tY]
    have h2 : cAn.cells A.outTape = A.tapeOf (ys.map (core A)) := by
      rw [← hAeq, hA2, hys, map_bitSym]
    rw [h2, encA_tapeOf]
  have hc0 : (S.initCfg x y).cells S.inTape = S.tapeOf ((xs ++ 4 :: ys).map (core S)) := by
    simp only [MultitapeTM.initCfg, if_true]; rw [input_word]
  -- the run of B
  set h0 := g.head (t0 A S)
  set hY := g.head (tY A S)
  have hh0 : h0 ≤ n := by
    have : aIdx A S (t0 A S) = some A.inTape := by simp [aIdx, t0]
    have e : h0 = cAn.head A.inTape := by simp only [h0, hg, repA, this]
    have := head_le A (A.initCfg x []) A.inTape n
    have h00 : (A.initCfg x []).head A.inTape = 0 := rfl
    rw [h00] at this; rw [e]; exact le_of_le_of_eq this (zero_add n)
  have hhY : hY ≤ n := by
    have e : hY = cAn.head A.outTape := by simp only [hY, hg, repA, aIdx_tY]
    have := head_le A (A.initCfg x []) A.outTape n
    have h00 : (A.initCfg x []).head A.outTape = 0 := rfl
    rw [h00] at this; rw [e]; exact le_of_le_of_eq this (zero_add n)
  set N := max h0 hY
  have run1 : (machine A S).step^[n] ((machine A S).initCfg x []) = g := by
    rw [initA, iterA A S _ n hnmin]
  have run2 : (machine A S).step g = rewCfg A S g h0 hY := haltA_step A S g (by show Sum.inl cAn.state = _; rw [hn])
  have run3 : (machine A S).step^[N + 1] (rewCfg A S g h0 hY) = startCfg A S g :=
    rew_iter A S g (xs ++ [4]) ys hx1' hy1 hg0 hgY N h0 hY rfl
  have run4 : startCfg A S g = repS A S g (xs.length + 1) (S.initCfg x y) :=
    start_eq A S x y cAn hinA
  have run5 : (machine A S).step^[m] (repS A S g (xs.length + 1) (S.initCfg x y)) =
      repS A S g (xs.length + 1) (S.step^[m] (S.initCfg x y)) :=
    iterS A S xs ys hx1 hx4 hy1 g hg0 hgY _ hc0 m hmmin
  have total : (machine A S).step^[m + (N + 1) + 1 + n] ((machine A S).initCfg x []) =
      repS A S g (xs.length + 1) (S.step^[m] (S.initCfg x y)) := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      run1, Function.iterate_one, run2, run3, run4, run5]
  refine ⟨m + (N + 1) + 1 + n, ?_, ?_, ?_⟩
  · have h1 : (N : ℝ) ≤ tA := by
      have : N ≤ tA := by omega
      exact_mod_cast this
    have h2 : ((n : ℕ) : ℝ) ≤ tA := by exact_mod_cast hnle
    have h3 : ((m : ℕ) : ℝ) ≤ tS := by exact_mod_cast hmle
    have h4 : (0 : ℝ) ≤ tS := by positivity
    have h5 : (0 : ℝ) ≤ (x.length : ℝ) := by positivity
    push_cast
    linarith
  · rw [total]; show Sum.inr (Sum.inr _) = Sum.inr (Sum.inr _); rw [hm]
  · rw [total]
    have h1 : ((MultitapeTM.outTape (machine A S) : ℕ) ≠ 0 ∧
        (MultitapeTM.outTape (machine A S) : ℕ) < S.k) := by
      have := S.two_le_k; simp [MultitapeTM.outTape]; omega
    simp only [repS, h1, and_self, dite_true, ne_eq, not_false_eq_true]
    have ho : (⟨(MultitapeTM.outTape (machine A S) : ℕ), h1.2⟩ : Fin S.k) = S.outTape := rfl
    rw [ho, ← hSeq, hS2, map_bitSym, encS_tapeOf, map_bitSym, core_machine]



