-- Prove2me | solution 1 for OAI.Computability.IntegerMultiplication.sub_nlogn_integer_multiplication
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T16:44:25.608547+00:00
-- url     : https://prove2.me/submissions/6275d047-22e7-42a5-9a0f-005d2c6b7f04

import Definitions.hex_d9.hex_75.Def_OAIIntMulBelowNLogN
import Theorems.hex_74.hex_82.Thm_IntMul_Kappa_campaign_bound_inv_two_pow_182

namespace Q549Bridge

open OAI.Computability.IntegerMultiplication

/-! ### Traces and two-way tapes -/

theorem trace_trans {X : Type*} {step : X → Option X} {a b c : X} {n m : ℕ}
    (h : Trace step a n b) (h' : Trace step b m c) : Trace step a (n + m) c := by
  induction h with
  | nil x => simpa using h'
  | @cons x y z k hxy _ ih =>
    rw [Nat.add_assoc]
    exact Trace.cons hxy (ih h')

theorem trace_one {X : Type*} {step : X → Option X} {a b : X} (h : step a = some b) :
    Trace step a 1 b :=
  Trace.cons h (Trace.nil b)

theorem absolute_apply {A : Type*} (T : TM.Tape A) (s : A) (d : TM.Move) (j : ℤ) :
    (TM.Tape.apply (s, d) T).absolute j = if j = T.pos then s else T.absolute j := by
  unfold TM.Tape.apply TM.Tape.absolute
  dsimp only
  by_cases h : j = T.pos
  · subst h
    rw [if_pos rfl, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    congr 1
    omega

theorem pos_apply {A : Type*} (T : TM.Tape A) (s : A) (d : TM.Move) :
    (TM.Tape.apply (s, d) T).pos = T.pos + d.shift := rfl

theorem view_zero {A : Type*} (T : TM.Tape A) : T.view 0 = T.absolute T.pos := by
  simp [TM.Tape.absolute]

/-! ### Binary values -/

theorem val_append_singleton (s : List Bool) (b : Bool) :
    IntMul.val (s ++ [b]) = 2 * IntMul.val s + b.toNat := by
  simp [IntMul.val, List.foldl_append]

theorem bin_succ (k m : ℕ) :
    IntMul.bin (k + 1) m = IntMul.bin k (m / 2) ++ [m.testBit 0] := by
  unfold IntMul.bin
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1
    funext i
    have hi := i.isLt
    have e : k + 1 - 1 - (i.castSucc : ℕ) = (k - 1 - (i : ℕ)) + 1 := by
      simp only [Fin.val_castSucc]; omega
    rw [e, Nat.testBit_succ]
  · simp

theorem val_bin (k m : ℕ) (h : m < 2 ^ k) : IntMul.val (IntMul.bin k m) = m := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by simpa using h
    subst this
    simp [IntMul.bin, IntMul.val]
  | succ k ih =>
    rw [bin_succ, val_append_singleton, ih (m / 2) (by rw [pow_succ] at h; omega)]
    have : (m.testBit 0).toNat = m % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;> simp [h2]
    omega

theorem val_lt (s : List Bool) : IntMul.val s < 2 ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [IntMul.val]
  | append_singleton s b ih =>
    rw [val_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    omega

/-! ### The simulating machine -/

variable (M : IntMul.MultitapeTM)

/-- States: `inl 0`, `inl 1` set up the left markers, `inl 2` is final, `inr q` simulates `q`. -/
abbrev St := Fin 3 ⊕ M.K

def conv : IntMul.Move → TM.Move
  | .left => .left
  | .stay => .stay
  | .right => .right

open Classical in
noncomputable def rule : TM.Rule M.Sym (St M) (Fin M.k) := fun q a =>
  match q with
  | .inl 0 => some (.inl 1, fun i => (a i, .left))
  | .inl 1 => some (.inr M.qStart, fun _ => (M.startSym, .stay))
  | .inl _ => none
  | .inr q =>
    if q = M.qHalt then
      if a M.outTape = M.startSym then
        some (.inl 2, fun i => (if i = M.outTape then M.blank else a i, .stay))
      else
        some (.inr q, fun i => (a i, if i = M.outTape then .left else .stay))
    else
      some (.inr (M.δ q a).1, fun i => (((M.δ q a).2 i).1, conv ((M.δ q a).2 i).2))

/-- The start symbol sits in cell `0` of every tape and nowhere else. -/
def Inv (c : M.Cfg) : Prop := ∀ i p, c.cells i p = M.startSym ↔ p = 0

/-- The two-way configuration represents the one-way one, shifted left by one cell. -/
structure Rel (c : M.Cfg) (x : TM.Config M.Sym (St M) (Fin M.k)) : Prop where
  pc : x.pc = .inr c.state
  pos : ∀ i, (x.tape i).pos = (c.head i : ℤ) - 1
  abs : ∀ i (j : ℤ), (x.tape i).absolute j =
    if -1 ≤ j then c.cells i (j + 1).toNat else M.blank

theorem inv_step (c : M.Cfg) (h : Inv M c) : Inv M (M.step c) := by
  intro i p
  show Function.update (c.cells i) (c.head i) _ p = M.startSym ↔ p = 0
  by_cases hp : p = c.head i
  · subst hp
    rw [Function.update_self]
    by_cases hs : c.cells i (c.head i) = M.startSym
    · have := (M.start_preserved c.state (fun i => c.cells i (c.head i)) i hs).1
      exact ⟨fun _ => (h i _).1 hs, fun _ => this⟩
    · have := M.start_only_at_start c.state (fun i => c.cells i (c.head i)) i hs
      exact ⟨fun e => absurd e this, fun e => absurd ((h i _).2 e) hs⟩
  · rw [Function.update_of_ne hp]
    exact h i p

theorem inv_iterate (c : M.Cfg) (h : Inv M c) (n : ℕ) : Inv M (M.step^[n] c) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step M _ ih

theorem head_step_le (c : M.Cfg) (i : Fin M.k) : (M.step c).head i ≤ c.head i + 1 := by
  simp only [IntMul.MultitapeTM.step]
  split <;> omega

theorem head_iterate_le (c : M.Cfg) (i : Fin M.k) (n : ℕ) :
    (M.step^[n] c).head i ≤ c.head i + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (head_step_le M _ i).trans (by omega)

theorem step_halt (c : M.Cfg) (h : c.state = M.qHalt) : M.step c = c := by
  obtain ⟨s, cells, head⟩ := c
  subst h
  simp only [IntMul.MultitapeTM.step, M.halt_fixed, Function.update_eq_self]

theorem iterate_halt (c : M.Cfg) (h : c.state = M.qHalt) (n : ℕ) : M.step^[n] c = c :=
  Function.iterate_fixed (step_halt M c h) n

theorem rel_read {c : M.Cfg} {x : TM.Config M.Sym (St M) (Fin M.k)} (h : Rel M c x) :
    (fun i => (x.tape i).view 0) = fun i => c.cells i (c.head i) := by
  funext i
  rw [view_zero, h.abs, h.pos, if_pos (by omega)]
  congr 1
  omega

theorem sim_step {c : M.Cfg} {x : TM.Config M.Sym (St M) (Fin M.k)} (h : Rel M c x)
    (hi : Inv M c) (hq : c.state ≠ M.qHalt) :
    ∃ y, TM.advance (rule M) x = some y ∧ Rel M (M.step c) y := by
  have hr : rule M x.pc (fun i => (x.tape i).view 0) =
      some (.inr (M.δ c.state (fun i => c.cells i (c.head i))).1,
        fun i => (((M.δ c.state (fun i => c.cells i (c.head i))).2 i).1,
          conv ((M.δ c.state (fun i => c.cells i (c.head i))).2 i).2)) := by
    rw [rel_read M h, h.pc]
    simp only [rule, if_neg hq]
  refine ⟨_, by rw [TM.advance, hr]; rfl, ?_⟩
  refine ⟨rfl, fun i => ?_, fun i j => ?_⟩
  · dsimp only
    rw [pos_apply, h.pos]
    simp only [IntMul.MultitapeTM.step]
    have hl : ((M.δ c.state (fun i => c.cells i (c.head i))).2 i).2 = IntMul.Move.left →
        1 ≤ c.head i := by
      intro e
      by_contra h0
      have h0' : c.head i = 0 := by omega
      exact (M.start_preserved c.state (fun i => c.cells i (c.head i)) i
        ((hi i _).2 h0')).2 e
    revert hl
    cases ((M.δ c.state (fun i => c.cells i (c.head i))).2 i).2 with
    | left =>
      intro hl
      have := hl rfl
      simp only [conv, TM.Move.shift]
      omega
    | stay => intro _; simp [conv, TM.Move.shift]
    | right => intro _; simp [conv, TM.Move.shift]
  · dsimp only
    rw [absolute_apply, h.pos, h.abs]
    simp only [IntMul.MultitapeTM.step]
    by_cases hj : j = (c.head i : ℤ) - 1
    · have e : (j + 1).toNat = c.head i := by omega
      rw [if_pos hj, if_pos (by omega : -1 ≤ j), e, Function.update_self]
    · rw [if_neg hj]
      by_cases h1 : -1 ≤ j
      · have e : (j + 1).toNat ≠ c.head i := by omega
        rw [if_pos h1, if_pos h1, Function.update_of_ne e]
      · rw [if_neg h1, if_neg h1]

theorem sim_run (c : M.Cfg) (x : TM.Config M.Sym (St M) (Fin M.k)) (h : Rel M c x)
    (hi : Inv M c) (n : ℕ) (hn : ∀ s < n, (M.step^[s] c).state ≠ M.qHalt) :
    ∃ y, Trace (TM.advance (rule M)) x n y ∧ Rel M (M.step^[n] c) y := by
  induction n with
  | zero => exact ⟨x, Trace.nil x, by simpa using h⟩
  | succ n ih =>
    obtain ⟨y, ht, hr⟩ := ih (fun s hs => hn s (by omega))
    obtain ⟨z, hz, hr'⟩ := sim_step M hr (inv_iterate M c hi n) (hn n (by omega))
    refine ⟨z, trace_trans ht (trace_one hz), ?_⟩
    rw [Function.iterate_succ_apply']
    exact hr'

/-- After the source halts: walk the output head back to the marker and erase it. -/
theorem clean_run (c : M.Cfg) (hi : Inv M c) (hq : c.state = M.qHalt) (h : ℕ)
    (x : TM.Config M.Sym (St M) (Fin M.k)) (hpc : x.pc = .inr c.state)
    (hpos : (x.tape M.outTape).pos = (h : ℤ) - 1)
    (habs : ∀ j : ℤ, (x.tape M.outTape).absolute j =
      if -1 ≤ j then c.cells M.outTape (j + 1).toNat else M.blank) :
    ∃ y, Trace (TM.advance (rule M)) x (h + 1) y ∧ TM.advance (rule M) y = none ∧
      ∀ j : ℤ, (y.tape M.outTape).absolute j =
        if 0 ≤ j then c.cells M.outTape (j + 1).toNat else M.blank := by
  have hread : ∀ (x : TM.Config M.Sym (St M) (Fin M.k)) (h : ℕ),
      (x.tape M.outTape).pos = (h : ℤ) - 1 →
      (∀ j : ℤ, (x.tape M.outTape).absolute j =
        if -1 ≤ j then c.cells M.outTape (j + 1).toNat else M.blank) →
      (x.tape M.outTape).view 0 = c.cells M.outTape h := by
    intro x h hpos habs
    rw [view_zero, habs, hpos, if_pos (by omega)]
    congr 1
    omega
  induction h generalizing x with
  | zero =>
    have hs : (x.tape M.outTape).view 0 = M.startSym := by
      rw [hread x 0 hpos habs]; exact (hi _ _).2 rfl
    have hr : rule M x.pc (fun i => (x.tape i).view 0) =
        some (.inl 2, fun i => (if i = M.outTape then M.blank else (x.tape i).view 0,
          .stay)) := by
      rw [hpc]
      simp only [rule, if_pos hq, if_pos hs]
    refine ⟨_, trace_one (by rw [TM.advance, hr]; rfl), ?_, fun j => ?_⟩
    · simp [TM.advance, rule]
    · dsimp only
      rw [absolute_apply, hpos, habs, if_pos rfl]
      by_cases hj : j = ((0 : ℕ) : ℤ) - 1
      · rw [if_pos hj, if_neg (by omega : ¬ 0 ≤ j)]
      · rw [if_neg hj]
        by_cases h0 : 0 ≤ j
        · rw [if_pos h0, if_pos (by omega : -1 ≤ j)]
        · rw [if_neg h0, if_neg (by omega : ¬ -1 ≤ j)]
  | succ h ih =>
    have hs : (x.tape M.outTape).view 0 ≠ M.startSym := by
      rw [hread x (h + 1) hpos habs]
      intro e
      have := (hi _ _).1 e
      omega
    have hr : rule M x.pc (fun i => (x.tape i).view 0) =
        some (.inr c.state, fun i => ((x.tape i).view 0,
          if i = M.outTape then .left else .stay)) := by
      rw [hpc]
      simp only [rule, if_pos hq, if_neg hs]
    let x' : TM.Config M.Sym (St M) (Fin M.k) :=
      ⟨.inr c.state, fun i => TM.Tape.apply ((x.tape i).view 0,
        if i = M.outTape then .left else .stay) (x.tape i)⟩
    have hx' : TM.advance (rule M) x = some x' := by rw [TM.advance, hr]; rfl
    have hpos' : (x'.tape M.outTape).pos = (h : ℤ) - 1 := by
      show (TM.Tape.apply _ _).pos = _
      rw [pos_apply, hpos, if_pos rfl]
      simp only [TM.Move.shift]
      omega
    have habs' : ∀ j : ℤ, (x'.tape M.outTape).absolute j =
        if -1 ≤ j then c.cells M.outTape (j + 1).toNat else M.blank := by
      intro j
      show (TM.Tape.apply _ _).absolute j = _
      rw [absolute_apply]
      by_cases hj : j = (x.tape M.outTape).pos
      · rw [if_pos hj, view_zero, ← hj, habs]
      · rw [if_neg hj, habs]
    obtain ⟨y, ht, hn, hy⟩ := ih x' rfl hpos' habs'
    refine ⟨y, ?_, hn, hy⟩
    have := trace_trans (trace_one hx') ht
    rwa [Nat.add_comm 1] at this

/-- Every initial one-way tape: marker, then a word, then blanks. -/
theorem inv_init (x y : List Bool) : Inv M (M.initCfg x y) := by
  have hd := M.syms_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨hbs, -⟩, ⟨hs0, hs1, hss⟩, -⟩ := hd
  have key : ∀ (w : List M.Sym), (∀ a ∈ w, a ≠ M.startSym) → ∀ p,
      M.tapeOf w p = M.startSym ↔ p = 0 := by
    intro w hw p
    cases p with
    | zero => simp [IntMul.MultitapeTM.tapeOf]
    | succ p =>
      have : w.getD p M.blank ≠ M.startSym := by
        rw [List.getD_eq_getElem?_getD]
        cases e : w[p]? with
        | none => simpa using hbs
        | some a => simpa using hw a (List.mem_of_getElem? e)
      simpa [IntMul.MultitapeTM.tapeOf] using this
  have hbit : ∀ b, M.bitSym b ≠ M.startSym := by
    intro b
    cases b
    · simpa [IntMul.MultitapeTM.bitSym] using Ne.symm hs0
    · simpa [IntMul.MultitapeTM.bitSym] using Ne.symm hs1
  intro i p
  simp only [IntMul.MultitapeTM.initCfg]
  split
  · refine key _ (fun a ha => ?_) p
    simp only [List.mem_append, List.mem_cons, List.mem_map] at ha
    rcases ha with ⟨b, -, rfl⟩ | rfl | ⟨b, -, rfl⟩
    · exact hbit b
    · exact Ne.symm hss
    · exact hbit b
  · exact key [] (by simp) p

/-- The two set-up steps. -/
theorem setup (x y : List Bool) (initTape : Fin M.k → TM.Tape M.Sym)
    (hin : initTape M.inTape = TM.Tape.loaded M.blank
      (x.map M.bitSym ++ [M.sep] ++ y.map M.bitSym))
    (hother : ∀ i, i ≠ M.inTape → initTape i = TM.Tape.loaded M.blank []) :
    ∃ x₂, Trace (TM.advance (rule M)) { pc := .inl 0, tape := initTape } 2 x₂ ∧
      Rel M (M.initCfg x y) x₂ := by
  let x₀ : TM.Config M.Sym (St M) (Fin M.k) := { pc := .inl 0, tape := initTape }
  let x₁ : TM.Config M.Sym (St M) (Fin M.k) :=
    ⟨.inl 1, fun i => TM.Tape.apply ((initTape i).view 0, .left) (initTape i)⟩
  let x₂ : TM.Config M.Sym (St M) (Fin M.k) :=
    ⟨.inr M.qStart, fun i => TM.Tape.apply (M.startSym, .stay) (x₁.tape i)⟩
  have h1 : TM.advance (rule M) x₀ = some x₁ := rfl
  have h2 : TM.advance (rule M) x₁ = some x₂ := rfl
  refine ⟨x₂, trace_trans (trace_one h1) (trace_one h2), rfl, fun i => ?_, fun i j => ?_⟩
  all_goals
    have hp : (initTape i).pos = 0 := by
      by_cases hi : i = M.inTape
      · subst hi; rw [hin]; rfl
      · rw [hother i hi]; rfl
    have hp1 : (x₁.tape i).pos = -1 := by
      show (TM.Tape.apply _ _).pos = _
      rw [pos_apply, hp]; rfl
  · show (TM.Tape.apply _ _).pos = _
    rw [pos_apply, hp1]
    rfl
  · show (TM.Tape.apply _ _).absolute j = _
    rw [absolute_apply, hp1]
    have hload : ∀ (w : List M.Sym) (j : ℤ), -1 ≤ j → j ≠ -1 →
        (TM.Tape.loaded M.blank w).absolute j = M.tapeOf w (j + 1).toNat := by
      intro w j h1 h2
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
      have e : ((n : ℤ) + 1).toNat = n + 1 := by omega
      rw [e]
      simp [TM.Tape.loaded, TM.Tape.absolute, IntMul.MultitapeTM.tapeOf]
    have hneg : ∀ (w : List M.Sym) (j : ℤ), j < 0 →
        (TM.Tape.loaded M.blank w).absolute j = M.blank := by
      intro w j hj
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = Int.negSucc n := ⟨(-j - 1).toNat, by omega⟩
      simp [TM.Tape.loaded, TM.Tape.absolute]
    have hcells : ∃ w, initTape i = TM.Tape.loaded M.blank w ∧
        (M.initCfg x y).cells i = M.tapeOf w := by
      by_cases hi : i = M.inTape
      · subst hi
        refine ⟨_, hin, ?_⟩
        simp [IntMul.MultitapeTM.initCfg]
      · exact ⟨[], hother i hi, by simp [IntMul.MultitapeTM.initCfg, hi]⟩
    obtain ⟨w, hw, hc⟩ := hcells
    by_cases hj : j = -1
    · subst hj
      rw [if_pos rfl, if_pos le_rfl, hc]
      rfl
    · rw [if_neg hj]
      show (TM.Tape.apply _ _).absolute j = _
      rw [absolute_apply, hp]
      have hsame : (if j = 0 then (initTape i).view 0 else (initTape i).absolute j) =
          (initTape i).absolute j := by
        split
        · next h0 => rw [view_zero, hp, h0]
        · rfl
      rw [hsame, hw, hc]
      by_cases h1 : -1 ≤ j
      · rw [if_pos h1, hload w j h1 hj]
      · rw [if_neg h1, hneg w j (by omega)]

/-- The whole run on one input, from a halting time `t` of the source machine. -/
theorem run (x y w : List Bool) (t : ℕ) (hh : M.HaltsWithOutput x y t w) :
    ∃ (finish : TM.Config M.Sym (St M) (Fin M.k)) (t' : ℕ), t' ≤ 2 * t + 3 ∧
      (∃ initTape : Fin M.k → TM.Tape M.Sym,
        initTape M.inTape = TM.Tape.loaded M.blank
          (x.map M.bitSym ++ [M.sep] ++ y.map M.bitSym) ∧
        (∀ i, i ≠ M.inTape → initTape i = TM.Tape.loaded M.blank []) ∧
        Trace (TM.advance (rule M)) { pc := .inl 0, tape := initTape } t' finish) ∧
      TM.advance (rule M) finish = none ∧
      TM.whole M.blank (w.map M.bitSym) (finish.tape M.outTape) := by
  classical
  have hex : ∃ s, (M.step^[s] (M.initCfg x y)).state = M.qHalt := ⟨t, hh.1⟩
  set t₀ := Nat.find hex with ht₀
  have hhalt : (M.step^[t₀] (M.initCfg x y)).state = M.qHalt := Nat.find_spec hex
  have hle : t₀ ≤ t := Nat.find_min' hex hh.1
  have hfix : M.step^[t] (M.initCfg x y) = M.step^[t₀] (M.initCfg x y) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply]
    exact iterate_halt M _ hhalt _
  let initTape : Fin M.k → TM.Tape M.Sym := fun i =>
    if i = M.inTape then
      TM.Tape.loaded M.blank (x.map M.bitSym ++ [M.sep] ++ y.map M.bitSym)
    else TM.Tape.loaded M.blank []
  have hin : initTape M.inTape = TM.Tape.loaded M.blank
      (x.map M.bitSym ++ [M.sep] ++ y.map M.bitSym) := if_pos rfl
  have hother : ∀ i, i ≠ M.inTape → initTape i = TM.Tape.loaded M.blank [] :=
    fun i hi => if_neg hi
  obtain ⟨x₂, h2, hrel⟩ := setup M x y initTape hin hother
  obtain ⟨x₃, h3, hrel'⟩ := sim_run M _ x₂ hrel (inv_init M x y) t₀
    (fun s hs => Nat.find_min hex hs)
  set c := M.step^[t₀] (M.initCfg x y) with hc
  have hinv : Inv M c := inv_iterate M _ (inv_init M x y) t₀
  have hhead : c.head M.outTape ≤ t₀ := by
    have := head_iterate_le M (M.initCfg x y) M.outTape t₀
    have h0 : (M.initCfg x y).head M.outTape = 0 := rfl
    rw [h0, Nat.zero_add] at this
    exact this
  obtain ⟨y', h4, hnone, hout⟩ := clean_run M c hinv hhalt (c.head M.outTape) x₃
    hrel'.pc (hrel'.pos _) (hrel'.abs _)
  refine ⟨y', 2 + t₀ + (c.head M.outTape + 1), by omega,
    ⟨initTape, hin, hother, trace_trans (trace_trans h2 h3) h4⟩, hnone, ?_⟩
  funext j
  rw [hout]
  have hcells : c.cells M.outTape = M.tapeOf (w.map M.bitSym) := by
    rw [← hfix]; exact hh.2
  rcases j with n | n
  · have e : (Int.ofNat n + 1).toNat = n + 1 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have h0 : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n
    rw [if_pos h0, e, hcells]
    simp [TM.Tape.loaded, TM.Tape.absolute, IntMul.MultitapeTM.tapeOf]
  · rw [if_neg (by omega)]
    simp [TM.Tape.loaded, TM.Tape.absolute]

theorem goal : Goal := by
  obtain ⟨M, hall, c, hc, n₀, hbig⟩ :=
    IntMul.Kappa.campaign_bound_inv_two_pow_182
  choose T hT using hall
  have hd := M.syms_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨-, hb0, hb1, hbs⟩, ⟨-, -, -⟩, ⟨h01, h0s⟩, h1s⟩ := hd
  let T' : ℕ → ℝ := fun n => if h : 1 ≤ n then |T n h| else 0
  have hT' : ∀ n, 0 ≤ T' n := fun n => by
    simp only [T']; split
    · exact abs_nonneg _
    · exact le_rfl
  set B : ℝ := c + ∑ n ∈ Finset.range n₀, T' n with hB
  have hsum : 0 ≤ ∑ n ∈ Finset.range n₀, T' n := Finset.sum_nonneg fun n _ => hT' n
  have hBc : c ≤ B := by linarith
  have hB0 : 0 ≤ B := hc.le.trans hBc
  refine ⟨M.Sym, St M, Fin M.k, inferInstance, inferInstance, inferInstance, M.bitSym, M.sep,
    M.blank, M.inTape, M.outTape, .inl 0, rule M, ⌈2 * B + 3⌉₊, ?_, ?_, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> simp [IntMul.MultitapeTM.bitSym] at h ⊢
    · exact h01 h
    · exact h01 h.symm
  · intro b
    cases b
    · exact ⟨Ne.symm hb0, h0s⟩
    · exact ⟨Ne.symm hb1, h1s⟩
  · exact Ne.symm hbs
  · intro n hn x y hx hy
    set L : ℝ := ((max 1 (Nat.clog 2 n) : ℕ) : ℝ) ^ ((1 : ℝ) - (2 : ℝ)⁻¹ ^ (182 : ℕ))
      with hL
    have hL1 : 1 ≤ L := by
      refine Real.one_le_rpow (by exact_mod_cast le_max_left 1 _) ?_
      have : (2 : ℝ)⁻¹ ^ (182 : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hg : (n : ℝ) * ((IntMul.lg n : ℝ) ^ ((1 : ℝ) - 1 / 2 ^ 182)) = n * L := by
      rw [hL, IntMul.lg, max_comm, inv_pow, one_div]
    have hg1 : (1 : ℝ) ≤ n * L :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hL1
    have hbound : ∃ t : ℕ, (t : ℝ) ≤ B * (n * L) ∧
        M.HaltsWithOutput x y t (IntMul.bin (2 * n) (IntMul.val x * IntMul.val y)) := by
      by_cases h : n₀ ≤ n
      · obtain ⟨t, ht, hh⟩ := hbig n h hn x y hx hy
        refine ⟨t, ht.trans ?_, hh⟩
        dsimp only
        rw [hg]
        exact mul_le_mul_of_nonneg_right hBc (by linarith)
      · obtain ⟨t, ht, hh⟩ := hT n hn x y hx hy
        refine ⟨t, ht.trans ?_, hh⟩
        have h1 : T' n ≤ ∑ m ∈ Finset.range n₀, T' m :=
          Finset.single_le_sum (fun m _ => hT' m) (Finset.mem_range.2 (by omega))
        have h2 : T n hn ≤ T' n := by
          simp only [T', dif_pos (show 1 ≤ n from hn)]
          exact le_abs_self _
        calc T n hn ≤ B := by linarith
          _ = B * 1 := (mul_one B).symm
          _ ≤ B * (n * L) := mul_le_mul_of_nonneg_left hg1 hB0
    obtain ⟨t, ht, hh⟩ := hbound
    obtain ⟨finish, t', ht', hinit, hnone, hwhole⟩ := run M x y _ t hh
    refine ⟨finish, t', IntMul.bin (2 * n) (IntMul.val x * IntMul.val y), hinit, hnone, hwhole,
      by simp [IntMul.bin], ?_, ?_⟩
    · show IntMul.val _ = IntMul.val x * IntMul.val y
      apply val_bin
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul'' (hx ▸ val_lt x) (hy ▸ val_lt y)
    · have h1 : (t' : ℝ) ≤ 2 * t + 3 := by exact_mod_cast ht'
      have h2 : (t' : ℝ) ≤ (2 * B + 3) * (n * L) := by nlinarith
      calc (t' : ℝ) ≤ (2 * B + 3) * (n * L) := h2
        _ ≤ (⌈2 * B + 3⌉₊ : ℝ) * (n * L) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith)
        _ = _ := (mul_assoc _ _ _).symm

end Q549Bridge

theorem solution : OAI.Computability.IntegerMultiplication.Goal := Q549Bridge.goal
