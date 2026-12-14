-- Prove2me | solution 1 for CatalyticNC2.wide_compile
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:47:28.096085+00:00
-- url     : https://prove2.me/submissions/58451b12-b1bb-48ca-88f3-4821416b332e

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4d.hex_86.Def_CMatch_COMP

/-!
Wide compilation: simulate the width program at track length `logBudget |x|`, read the
requested track length `ω` from a register, grow the tape representation to `ω` blocks,
wipe it, and simulate the main program at track length `ω`.
-/

namespace WideC
open CatalyticMatching.General CatalyticMatching.Impl CatalyticMatching.Impl.Comp

section lift
variable {R R' : ℕ}

def liftCond (h : R ≤ R') : Cond R → Cond R'
  | .zero r => .zero (Fin.castLE h r)
  | .lt r s => .lt (Fin.castLE h r) (Fin.castLE h s)
  | .odd r => .odd (Fin.castLE h r)
  | .inSym v => .inSym v
  | .catSym v => .catSym v
  | .inOrigin => .inOrigin
  | .catOrigin => .catOrigin
  | .neg c => .neg (liftCond h c)

def liftOp (h : R ≤ R') : Op R → Op R'
  | .inc r => .inc (Fin.castLE h r)
  | .dec r => .dec (Fin.castLE h r)
  | .clr r => .clr (Fin.castLE h r)
  | .mov r s => .mov (Fin.castLE h r) (Fin.castLE h s)
  | .add r s => .add (Fin.castLE h r) (Fin.castLE h s)
  | .sub r s => .sub (Fin.castLE h r) (Fin.castLE h s)
  | .shl r => .shl (Fin.castLE h r)
  | .shr r => .shr (Fin.castLE h r)
  | .inL => .inL
  | .inR => .inR
  | .catL => .catL
  | .catR => .catR
  | .catW b => .catW b
  | .emit b => .emit b

def liftProg (h : R ≤ R') : Prog R → Prog R'
  | .skip => .skip
  | .op o => .op (liftOp h o)
  | .seq p q => .seq (liftProg h p) (liftProg h q)
  | .ite c p q => .ite (liftCond h c) (liftProg h p) (liftProg h q)
  | .loop c p => .loop (liftCond h c) (liftProg h p)

/-- `S` (on `R'` registers) extends `s` (on `R` registers). -/
def Sm (h : R ≤ R') (s : St R) (S : St R') : Prop :=
  (∀ r : Fin R, S.reg (Fin.castLE h r) = s.reg r) ∧ S.ih = s.ih ∧ S.ch = s.ch ∧
    S.cat = s.cat ∧ S.out = s.out

theorem liftCond_eval (h : R ≤ R') (x : List Bool) (c : Cond R) (s : St R) (S : St R')
    (hs : Sm h s S) : (liftCond h c).eval x S = c.eval x s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  induction c with
  | zero r => simp [liftCond, Cond.eval, h1]
  | lt r t => simp [liftCond, Cond.eval, h1]
  | odd r => simp [liftCond, Cond.eval, h1]
  | inSym v => simp [liftCond, Cond.eval, inSymAt, h2]
  | catSym v => simp [liftCond, Cond.eval, h3, h4]
  | inOrigin => simp [liftCond, Cond.eval, h2]
  | catOrigin => simp [liftCond, Cond.eval, h3]
  | neg c ih => simp [liftCond, Cond.eval, ih]

theorem Sm.setReg {h : R ≤ R'} {s : St R} {S : St R'} (hs : Sm h s S) (r : Fin R) (v : ℕ) :
    Sm h (setReg s r v) (setReg S (Fin.castLE h r) v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨?_, h2, h3, h4, h5⟩
  intro r'
  by_cases hr : r' = r
  · subst hr; simp [CatalyticMatching.Impl.setReg]
  · have hne : Fin.castLE h r' ≠ Fin.castLE h r := by
      intro he; apply hr; apply Fin.ext
      have := congrArg Fin.val he
      simpa using this
    simp only [CatalyticMatching.Impl.setReg]
    rw [Function.update_of_ne hne, Function.update_of_ne hr]
    exact h1 r'

theorem liftOp_sem (h : R ≤ R') (x : List Bool) (w : ℕ) (o : Op R) (s : St R) (S : St R')
    (hs : Sm h s S) : Sm h (o.sem x w s) ((liftOp h o).sem x w S) := by
  have hs' := hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  cases o with
  | inc r => simp only [liftOp, Op.sem]; rw [h1 r]; exact hs'.setReg r _
  | dec r => simp only [liftOp, Op.sem]; rw [h1 r]; exact hs'.setReg r _
  | clr r => simp only [liftOp, Op.sem]; exact hs'.setReg r _
  | mov r t => simp only [liftOp, Op.sem]; rw [h1 t]; exact hs'.setReg r _
  | add r t => simp only [liftOp, Op.sem]; rw [h1 r, h1 t]; exact hs'.setReg r _
  | sub r t => simp only [liftOp, Op.sem]; rw [h1 r, h1 t]; exact hs'.setReg r _
  | shl r => simp only [liftOp, Op.sem]; rw [h1 r]; exact hs'.setReg r _
  | shr r => simp only [liftOp, Op.sem]; rw [h1 r]; exact hs'.setReg r _
  | inL => exact ⟨h1, by simp [liftOp, Op.sem, h2], h3, h4, h5⟩
  | inR => exact ⟨h1, by simp [liftOp, Op.sem, h2], h3, h4, h5⟩
  | catL => exact ⟨h1, h2, by simp [liftOp, Op.sem, h3], h4, h5⟩
  | catR => exact ⟨h1, h2, by simp [liftOp, Op.sem, h3, h4], h4, h5⟩
  | catW b => exact ⟨h1, h2, h3, by simp [liftOp, Op.sem, h3, h4], h5⟩
  | emit b => exact ⟨h1, h2, h3, h4, by simp [liftOp, Op.sem, h5]⟩

theorem lift_exec (h : R ≤ R') {x : List Bool} {w : ℕ} {P : Prog R} {s s' : St R} {t : ℕ}
    (hE : Exec x w P s s' t) :
    ∀ S : St R', Sm h s S → ∃ S', Exec x w (liftProg h P) S S' t ∧ Sm h s' S' := by
  induction hE with
  | skip s => intro S hS; exact ⟨S, .skip S, hS⟩
  | op o s => intro S hS; exact ⟨_, .op (liftOp h o) S, liftOp_sem h x w o s S hS⟩
  | seq _ _ ih1 ih2 =>
    intro S hS
    obtain ⟨S1, e1, hS1⟩ := ih1 S hS
    obtain ⟨S2, e2, hS2⟩ := ih2 S1 hS1
    exact ⟨S2, .seq e1 e2, hS2⟩
  | iteT hc _ ih =>
    intro S hS
    obtain ⟨S1, e1, hS1⟩ := ih S hS
    exact ⟨S1, .iteT (by rw [liftCond_eval h x _ _ S hS]; exact hc) e1, hS1⟩
  | iteF hc _ ih =>
    intro S hS
    obtain ⟨S1, e1, hS1⟩ := ih S hS
    exact ⟨S1, .iteF (by rw [liftCond_eval h x _ _ S hS]; exact hc) e1, hS1⟩
  | loopF hc =>
    intro S hS
    exact ⟨S, .loopF (by rw [liftCond_eval h x _ _ S hS]; exact hc), hS⟩
  | loopT hc _ _ ih1 ih2 =>
    intro S hS
    obtain ⟨S1, e1, hS1⟩ := ih1 S hS
    obtain ⟨S2, e2, hS2⟩ := ih2 S1 hS1
    exact ⟨S2, .loopT (by rw [liftCond_eval h x _ _ S hS]; exact hc) e1 e2, hS2⟩

theorem Sm_init (h : R ≤ R') (x τ : List Bool) : Sm h (initSt x τ) (initSt x τ) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r; simp [initSt]

end lift

section L1
variable {R : ℕ} {x : List Bool} {w : ℕ}

theorem exec_ch {P : Prog R} {s s' : St R} {t : ℕ} (hE : Exec x w P s s' t) :
    s'.ch ≤ s.ch + t := by
  induction hE with
  | skip s => omega
  | op o s =>
    cases o <;> simp only [Op.sem, CatalyticMatching.Impl.setReg] <;> (try split_ifs) <;> omega
  | seq _ _ ih1 ih2 => omega
  | iteT _ _ ih => omega
  | iteF _ _ ih => omega
  | loopF _ => omega
  | loopT _ _ _ ih1 ih2 => omega

/-- Same heads, catalyst and output. -/
def Fr (s s' : St R) : Prop :=
  s'.ih = s.ih ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out

theorem Fr.refl (s : St R) : Fr s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Fr.trans {a b c : St R} (h1 : Fr a b) (h2 : Fr b c) : Fr a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

def shlN (u : Fin R) : ℕ → Prog R
  | 0 => .skip
  | k+1 => .seq (.op (.shl u)) (shlN u k)

theorem shlN_exec (u : Fin R) : ∀ (k : ℕ) (s : St R), s.reg u < 2^w →
    ∃ s', Exec x w (shlN u k) s s' k ∧ s'.reg u = (2^k * s.reg u) % 2^w ∧
      (∀ r, r ≠ u → s'.reg r = s.reg r) ∧ Fr s s' := by
  intro k
  induction k with
  | zero =>
    intro s hs
    exact ⟨s, .skip s, by simp [Nat.mod_eq_of_lt hs], fun _ _ => rfl, Fr.refl s⟩
  | succ k ih =>
    intro s hs
    have hP : 0 < 2^w := by positivity
    obtain ⟨s', he, hu, hr, hf⟩ := ih ((Op.shl u).sem x w s)
      (by simp [Op.sem, CatalyticMatching.Impl.setReg, Nat.mod_lt _ hP])
    refine ⟨s', ?_, ?_, ?_, ?_⟩
    · have := Exec.seq (Exec.op (x := x) (w := w) (Op.shl u) s) he
      rwa [Nat.add_comm] at this
    · rw [hu]
      simp only [Op.sem, CatalyticMatching.Impl.setReg, Function.update_self]
      rw [Nat.mul_mod_mod, pow_succ, Nat.mul_assoc]
    · intro r hne
      rw [hr r hne]
      simp [Op.sem, CatalyticMatching.Impl.setReg, Function.update_of_ne hne]
    · exact Fr.trans ⟨rfl, rfl, rfl, rfl⟩ hf

def Pre (ρ u : Fin R) (c : ℕ) : Prog R :=
  .seq (.op (.clr u)) (.seq (.op (.inc u))
    (.loop (.neg (.zero u)) (.seq (.op (.dec ρ)) (shlN u c))))

theorem pre_exec (ρ u : Fin R) (hne : ρ ≠ u) (c ℓ ω : ℕ) (hc : 1 ≤ c) (hw : w = c*ℓ)
    (s : St R) (hρ : s.reg ρ = ω) (hℓ : ℓ ≤ ω) :
    ∃ s' t, Exec x w (Pre ρ u c) s s' t ∧ t ≤ (ℓ+1)*(c+2) + 2 ∧ s'.reg ρ = ω - ℓ ∧ Fr s s' := by
  subst hw
  have hP : 0 < 2^(c*ℓ) := by positivity
  let I : St R → Prop := fun s1 =>
    ∃ i, i ≤ ℓ ∧ s1.reg u = 2^(c*i) % 2^(c*ℓ) ∧ s1.reg ρ = ω - i ∧ Fr s s1
  have hloop := Terminates.loop (x := x) (w := c*ℓ) (c := .neg (.zero u))
    (p := .seq (.op (.dec ρ)) (shlN u c)) I (fun s1 => s1.reg ρ + ℓ - ω) (c+1)
    (by
      rintro s1 ⟨i, hi, hu, hr, hf⟩ hcnd
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hcnd
      have hil : i < ℓ := by
        rcases Nat.lt_or_ge i ℓ with h | h
        · exact h
        · exfalso; apply hcnd; rw [hu, show i = ℓ by omega]; exact Nat.mod_self _
      have hlt : 2^(c*i) < 2^(c*ℓ) :=
        Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_left hil (by omega))
      rw [Nat.mod_eq_of_lt hlt] at hu
      let s2 := (Op.dec ρ).sem x (c*ℓ) s1
      have hu2 : s2.reg u = 2^(c*i) := by
        simp only [s2, Op.sem, CatalyticMatching.Impl.setReg]
        rw [Function.update_of_ne (Ne.symm hne)]; exact hu
      have hr2 : s2.reg ρ = ω - i - 1 := by
        simp only [s2, Op.sem, CatalyticMatching.Impl.setReg, Function.update_self]; rw [hr]
      obtain ⟨s3, he, hu3, hr3, hf3⟩ := shlN_exec (x := x) (w := c*ℓ) u c s2 (by rw [hu2]; exact hlt)
      refine ⟨s3, 1 + c, .seq (.op _ s1) he, ⟨⟨i+1, hil, ?_, ?_, ?_⟩, ?_⟩, by omega⟩
      · rw [hu3, hu2, ← pow_add]; congr 2; ring
      · rw [hr3 ρ hne, hr2]; omega
      · exact Fr.trans hf (Fr.trans ⟨rfl, rfl, rfl, rfl⟩ hf3)
      · show s3.reg ρ + ℓ - ω < s1.reg ρ + ℓ - ω
        rw [hr3 ρ hne, hr2, hr]; omega)
  let s0 := (Op.inc u).sem x (c*ℓ) ((Op.clr u).sem x (c*ℓ) s)
  have hI0 : I s0 := by
    refine ⟨0, Nat.zero_le _, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
    · simp [s0, Op.sem, CatalyticMatching.Impl.setReg]
    · simp only [s0, Op.sem, CatalyticMatching.Impl.setReg]
      rw [Function.update_of_ne hne, Function.update_of_ne hne]; simpa using hρ
  obtain ⟨s', t, he, ⟨⟨i, hi, hu, hr, hf⟩, hcnd⟩, ht⟩ := hloop s0 hI0
  have hμ : s0.reg ρ + ℓ - ω = ℓ := by
    have : s0.reg ρ = ω := by
      simp only [s0, Op.sem, CatalyticMatching.Impl.setReg]
      rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hρ
    omega
  simp only [hμ] at ht
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hcnd
  have hiℓ : i = ℓ := by
    rcases Nat.lt_or_ge i ℓ with h | h
    · exfalso
      have hlt : 2^(c*i) < 2^(c*ℓ) :=
        Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_left h (by omega))
      rw [hu, Nat.mod_eq_of_lt hlt] at hcnd
      have : 0 < 2^(c*i) := by positivity
      omega
    · omega
  refine ⟨s', 1 + (1 + t), .seq (.op _ s) (.seq (.op _ _) he), ?_, by rw [hr, hiℓ], hf⟩
  have : (ℓ+1)*(c+1+1) = (ℓ+1)*(c+2) := by ring
  omega

end L1
end WideC

namespace WideC
open CatalyticMatching.General CatalyticMatching.Impl CatalyticMatching.Impl.Comp

section sweeps
variable {d : ℕ}

/-- Sweep adding one more marked block (with unchanged, i.e. blank, data). -/
def extF : SwSpec d where
  q0 := (false, false)
  br := fun _ => true
  F := fun q W => (q, fun k => if k.val = 0 then true else W ⟨k.val, by omega⟩)

/-- Sweep clearing every data cell, keeping the markers. -/
def wipeF : SwSpec d where
  q0 := (false, false)
  br := fun _ => true
  F := fun q W => (q, fun k => if k.val = 0 then W ⟨0, by omega⟩ else false)

theorem ext_rep {R c ℓ : ℕ} {reg : Fin R → ℕ} {T : ℕ → Bool} (hd : R*c = d+1)
    (h : Rep (d := d) R c ℓ reg T) :
    Rep (d := d) R c (ℓ+1) reg (mix (extF (d := d)) T (ℓ+1)) := by
  have hcol : ∀ i < ℓ+1, ∀ k (hk : k < d+3), mix (extF (d := d)) T (ℓ+1) ((d+3)*i + k) =
      if k = 0 then true else T ((d+3)*i + k) := by
    intro i hi k hk
    rw [mix_col _ _ _ _ _ hk hi]
    simp [extF, win]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hcol i hi 0 (by omega)
    simpa using this
  · intro y hy
    rw [mix_ge _ _ _ _ hy]
    exact h.2.1 y (le_trans (Nat.mul_le_mul_left _ (by omega)) hy)
  · intro r
    exact lt_of_lt_of_le (h.2.2.1 r)
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
  · intro i hi r t ht
    have hk := rc_lt hd r t ht
    rw [show (d+3)*i + 2 + r.val*c + t = (d+3)*i + (2 + r.val*c + t) by ring, hcol i hi _ hk,
      if_neg (by omega)]
    by_cases hi' : i < ℓ
    · rw [← h.2.2.2 i hi' r t ht]; congr 1; ring
    · have hiℓ : i = ℓ := by omega
      subst hiℓ
      rw [h.2.1 _ (by omega)]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (h.2.2.1 r)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem wipe_rep {R c R' c' ℓ : ℕ} {reg : Fin R → ℕ} {T : ℕ → Bool} (hd' : R'*c' = d+1)
    (h : Rep (d := d) R c ℓ reg T) :
    Rep (d := d) R' c' ℓ (fun _ => 0) (mix (wipeF (d := d)) T (ℓ+1)) := by
  have hcol : ∀ i < ℓ+1, ∀ k (hk : k < d+3), mix (wipeF (d := d)) T (ℓ+1) ((d+3)*i + k) =
      if k = 0 then T ((d+3)*i) else false := by
    intro i hi k hk
    rw [mix_col _ _ _ _ _ hk hi]
    simp [wipeF, win]
  refine ⟨?_, ?_, fun _ => by positivity, ?_⟩
  · intro i hi
    have := hcol i (by omega) 0 (by omega)
    simp only [Nat.add_zero, if_true] at this
    rw [this]; exact h.1 i hi
  · intro y hy
    by_cases hy2 : (d+3)*(ℓ+1) ≤ y
    · rw [mix_ge _ _ _ _ hy2]; exact h.2.1 y hy
    · have hk : y - (d+3)*ℓ < d+3 := by rw [Nat.mul_succ] at hy2; omega
      have := hcol ℓ (by omega) _ hk
      rw [Nat.add_sub_cancel' hy] at this
      rw [this]
      split_ifs
      · exact h.2.1 _ le_rfl
      · rfl
  · intro i hi r t ht
    have hk := rc_lt hd' r t ht
    rw [show (d+3)*i + 2 + r.val*c' + t = (d+3)*i + (2 + r.val*c' + t) by ring,
      hcol i (by omega) _ hk, if_neg (by omega)]
    simp

end sweeps

section loops
variable {d R : ℕ} {code : List (AI d)} {x : List Bool}

def notCo (sn : Sens) : Bool := !sn.co

theorem cat_home {g : ℕ}
    (h0 : code[g]? = some (.test notCo (g+3))) (h1 : code[g+1]? = some (.prim .catL))
    (h2 : code[g+2]? = some (.jmp g)) (hlen : g + 3 ≤ code.length) (B : ℕ) (hB : 0 < B) :
    ∀ (k : ℕ) (s : St R) (T : ℕ → Bool), s.ch = k → s.ih ≤ x.length + 1 →
      s.ch ≤ s.cat.length →
      RunsTo (hstepC code x) HC.wh (cfgAt code g s T) (cfgAt code (g+3) { s with ch := 0 } T)
        (3*k+1) B := by
  intro k
  induction k with
  | zero =>
    intro s T hk hih hch
    have ht := step_test (x := x) s T (by omega) h0 hih hch
    have hp : notCo (sensSt x s) = false := by simp [notCo, sensSt, hk]
    rw [hp] at ht; simp only [Bool.false_eq_true, if_false] at ht
    have e : cfgAt code (g+3) s T = cfgAt code (g+3) { s with ch := 0 } T := by
      simp [cfgAt, hk]
    rw [e] at ht
    exact RunsTo.single ht (by simp [cfgAt, hB]) (by simp [cfgAt, hB])
  | succ k ih =>
    intro s T hk hih hch
    have ht := step_test (x := x) s T (by omega) h0 hih hch
    have hp : notCo (sensSt x s) = true := by simp [notCo, sensSt, hk]
    rw [hp] at ht; simp only [if_true] at ht
    obtain ⟨hpr, -, -, -⟩ := step_prim (x := x) (w := 0) (o := (Op.catL : Op R)) rfl s T
      (by omega) h1 hih hch
    let s1 : St R := { s with ch := s.ch - 1 }
    have e : cfgAt code (g+1+1) ((Op.catL : Op R).sem x 0 s) T = cfgAt code (g+2) s1 T := rfl
    rw [e] at hpr
    have hch1 : s1.ch ≤ s1.cat.length := by simp only [s1]; omega
    have hj := step_jmp (x := x) s1 T (by omega) h2 hih hch1
    have hrec := ih s1 T (by simp only [s1]; omega) hih hch1
    have := ((RunsTo.single ht (by simp [cfgAt, hB]) (by simp [cfgAt, hB])).trans
      (RunsTo.single hpr (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))).trans
      ((RunsTo.single hj (by simp [cfgAt, hB]) (by simp [cfgAt, hB])).trans hrec)
    rwa [show 1 + 1 + (1 + (3*k+1)) = 3*(k+1)+1 by ring] at this

theorem in_end {g : ℕ}
    (h0 : code[g]? = some (.test pEnd (g+3))) (h1 : code[g+1]? = some (.prim .inR))
    (h2 : code[g+2]? = some (.jmp g)) (hlen : g + 3 ≤ code.length) (B : ℕ) (hB : 0 < B) :
    ∀ (m : ℕ) (s : St R) (T : ℕ → Bool), s.ih + m = x.length + 1 → s.ch ≤ s.cat.length →
      RunsTo (hstepC code x) HC.wh (cfgAt code g s T)
        (cfgAt code (g+3) { s with ih := x.length + 1 } T) (3*m+1) B := by
  intro m
  induction m with
  | zero =>
    intro s T hm hch
    have hih : s.ih = x.length + 1 := by omega
    have ht := step_test (x := x) s T (by omega) h0 (by omega) hch
    have hp : pEnd (sensSt x s) = false := by simp [pEnd, sensSt, hih]
    rw [hp] at ht; simp only [Bool.false_eq_true, if_false] at ht
    have e : cfgAt code (g+3) s T = cfgAt code (g+3) { s with ih := x.length + 1 } T := by
      simp [cfgAt, hih]
    rw [e] at ht
    exact RunsTo.single ht (by simp [cfgAt, hB]) (by simp [cfgAt, hB])
  | succ m ih =>
    intro s T hm hch
    have hkL : s.ih ≤ x.length := by omega
    have ht := step_test (x := x) s T (by omega) h0 (by omega) hch
    have hp : pEnd (sensSt x s) = true := by
      simp only [pEnd, sensSt]
      by_cases k0 : s.ih = 0
      · simp [k0]
      · have : s.ih - 1 < x.length := by omega
        simp [k0, this]
    rw [hp] at ht; simp only [if_true] at ht
    obtain ⟨hpr, -, -, -⟩ := step_prim (x := x) (w := 0) (o := (Op.inR : Op R)) rfl s T
      (by omega) h1 (by omega) hch
    let s1 : St R := { s with ih := s.ih + 1 }
    have e : cfgAt code (g+1+1) ((Op.inR : Op R).sem x 0 s) T = cfgAt code (g+2) s1 T := by
      simp [cfgAt, Op.sem, s1, hkL]
    rw [e] at hpr
    have hch1 : s1.ch ≤ s1.cat.length := hch
    have hj := step_jmp (x := x) s1 T (by omega) h2 (by simp only [s1]; omega) hch1
    have hrec := ih s1 T (by simp only [s1]; omega) hch1
    have := ((RunsTo.single ht (by simp [cfgAt, hB]) (by simp [cfgAt, hB])).trans
      (RunsTo.single hpr (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))).trans
      ((RunsTo.single hj (by simp [cfgAt, hB]) (by simp [cfgAt, hB])).trans hrec)
    rwa [show 1 + 1 + (1 + (3*m+1)) = 3*(m+1)+1 by ring] at this

def extLoop (R c : ℕ) (ρ : Fin R) (g : ℕ) : List (AI d) :=
  [compileCond R c (.zero ρ) false (g+6)] ++ compileOp R c (.dec ρ) (g+1) ++
    [.sweep extF 0, .jmp g]

theorem ext_loop {c : ℕ} (hd : R*c = d+1) (hc1 : 1 ≤ c) (ρ : Fin R) {g : ℕ}
    (hS : Seg code g (extLoop (d := d) R c ρ g)) :
    ∀ (n ℓ : ℕ) (s : St R) (T : ℕ → Bool), 1 ≤ ℓ → Rep (d := d) R c ℓ s.reg T → s.reg ρ = n →
      s.ih ≤ x.length + 1 → s.ch ≤ s.cat.length →
      ∃ (s' : St R) (T' : ℕ → Bool) (m : ℕ), m ≤ (n+1) * (4 * sweepTime d (ℓ+n) + 2) ∧
        RunsTo (hstepC code x) HC.wh (cfgAt code g s T) (cfgAt code (g+6) s' T') m
          ((d+3)*(ℓ+n+2)) ∧
        Rep (d := d) R c (ℓ+n) s'.reg T' ∧ Fr s s' := by
  have hlen : g + 6 ≤ code.length := by simpa [extLoop, compileOp] using hS.1
  have c0 : code[g]? = some (compileCond R c (.zero ρ) false (g+6)) := by
    simpa [extLoop, compileOp] using hS.2 0 (by simp [extLoop, compileOp])
  have hSd : Seg code (g+1) (compileOp R c (.dec ρ) (g+1)) := by
    have := hS.left.right
    simpa using this
  have c4 : code[g+4]? = some (.sweep extF 0) := by
    simpa [extLoop, compileOp] using hS.2 4 (by simp [extLoop, compileOp])
  have c5 : code[g+5]? = some (.jmp g) := by
    simpa [extLoop, compileOp] using hS.2 5 (by simp [extLoop, compileOp])
  intro n
  induction n with
  | zero =>
    intro ℓ s T hℓ hR hn hih hch
    obtain ⟨T1, n1, hn1, h1, hr1⟩ := cond_sim (x := x) hd hc1 hℓ (.zero ρ) false (g+6) g s T c0
      (by omega) hR hih hch
    have e : ((Cond.zero ρ).eval x s == false) = false := by simp [Cond.eval, hn]
    rw [e] at h1; simp only [Bool.false_eq_true, if_false] at h1
    refine ⟨s, T1, n1, ?_, h1, hr1, Fr.refl s⟩
    simp only [Nat.add_zero, Nat.zero_add, Nat.one_mul]; omega
  | succ n ih =>
    intro ℓ s T hℓ hR hn hih hch
    have hB : (0:ℕ) < (d+3)*(ℓ+2) := by positivity
    obtain ⟨T1, n1, hn1, h1, hr1⟩ := cond_sim (x := x) hd hc1 hℓ (.zero ρ) false (g+6) g s T c0
      (by omega) hR hih hch
    have e : ((Cond.zero ρ).eval x s == false) = true := by simp [Cond.eval, hn]
    rw [e] at h1; simp only [if_true] at h1
    obtain ⟨T2, n2, hn2, h2, hr2, hi2, hc2⟩ := op_sim (x := x) (w := c*ℓ) hd rfl (.dec ρ) (g+1)
      s T1 hSd hr1 hih hch
    let s2 : St R := (Op.dec ρ).sem x (c*ℓ) s
    have h2' : RunsTo (hstepC code x) HC.wh (cfgAt code (g+1) s T1) (cfgAt code (g+4) s2 T2) n2
        ((d+3)*(ℓ+2)) := h2
    have hr2' : Rep (d := d) R c ℓ s2.reg T2 := hr2
    have hi2' : s2.ih ≤ x.length + 1 := hi2
    have hc2' : s2.ch ≤ s2.cat.length := hc2
    have h3 := sweep_gen (x := x) (sp := extF) (j := 0) s2 T2 s2.reg c4 (by omega) hr2' hi2' hc2'
    have ebr : (extF (d := d)).br (qs (extF (d := d)) T2 (ℓ+1)) = true := rfl
    rw [ebr] at h3; simp only [if_true] at h3
    have hj := step_jmp (x := x) s2 (mix (extF (d := d)) T2 (ℓ+1)) (by omega) c5 hi2' hc2'
    have hreg : s2.reg ρ = n := by
      simp only [s2, Op.sem, CatalyticMatching.Impl.setReg, Function.update_self]; omega
    obtain ⟨s', T', m, hm, hrun, hrep, hfr⟩ := ih (ℓ+1) s2 _ (by omega) (ext_rep hd hr2') hreg
      hi2' hc2'
    have e1 : ℓ + 1 + n = ℓ + (n+1) := by omega
    rw [e1] at hm hrun hrep
    have hmono : (d+3)*(ℓ+2) ≤ (d+3)*(ℓ+(n+1)+2) := Nat.mul_le_mul_left _ (by omega)
    refine ⟨s', T', n1 + n2 + sweepTime d ℓ + 1 + m, ?_, ?_, hrep,
      Fr.trans ⟨rfl, rfl, rfl, rfl⟩ hfr⟩
    · have hst := sweepTime_mono d (show ℓ ≤ ℓ + (n+1) by omega)
      have e2 : (n+1+1) * (4 * sweepTime d (ℓ+(n+1)) + 2) =
          (n+1) * (4 * sweepTime d (ℓ+(n+1)) + 2) + (4 * sweepTime d (ℓ+(n+1)) + 2) := by ring
      rw [e2]
      generalize (n+1) * (4 * sweepTime d (ℓ+(n+1)) + 2) = X at hm ⊢
      omega
    · exact ((((h1.mono hmono).trans (h2'.mono hmono)).trans (h3.mono hmono)).trans
        (RunsTo.single hj (by simp [cfgAt]) (by simp [cfgAt]))).trans hrun

end loops
end WideC

namespace WideC
open CatalyticMatching.General CatalyticMatching.Impl CatalyticMatching.Impl.Comp

theorem seg_at {d : ℕ} (a l z : List (AI d)) (b : ℕ) (hb : a.length = b) (code : List (AI d))
    (hcode : code = a ++ (l ++ z)) : Seg code b l := by
  subst hb; subst hcode
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.getElem?_append_right (by omega)]
  simp [List.getElem?_append_left hk]

theorem start_exec {R : ℕ} (r0 : Fin R) (hr0 : r0.val = 0) (x τ : List Bool) (w : ℕ)
    (hw : x.length + 2 < 2^w) {P : Prog R} {s' : St R} {t : ℕ}
    (hE : Exec x w P (initSt x τ) s' t) :
    Exec x w (.seq (I2code r0) P) (uSt r0 x.length τ (x.length+1)) s'
      (3*(x.length+1)+1+1 + t) := by
  have hl := loop_exec r0 x τ w hw (x.length+1) le_rfl
  have hi := Exec.seq hl (Exec.op (x := x) (w := w) (Op.inc r0) (uSt r0 x.length τ 0))
  have e : Op.sem x w (Op.inc r0) (uSt r0 x.length τ 0) = initSt x τ := by
    simp only [Op.sem, CatalyticMatching.Impl.setReg, uSt, initSt, Function.update_self,
      Function.update_idem]
    rw [Nat.mod_eq_of_lt (by omega)]
    congr 1
    funext r
    by_cases hr : r = r0
    · subst hr; simp [hr0]
    · rw [Function.update_of_ne hr]
      have : r.val ≠ 0 := fun h => hr (Fin.ext (h.trans hr0.symm))
      simp [this]
  rw [e] at hi
  exact Exec.seq hi hE

theorem sweepTime_le (d m : ℕ) : sweepTime d m ≤ (m+1)*(6*d+17) := by
  unfold sweepTime; nlinarith

theorem bound_arith (d ω : ℕ) (h : 1 ≤ ω) : (d+3)*(ω+2) ≤ 3*(d+3)*ω := by nlinarith

theorem final_arith (σ c Ω N n1 n2 n3 n4 n5 n6 n7 : ℕ) (hΩ : 1 ≤ Ω) (hN : 1 ≤ N)
    (h1 : n1 ≤ N * (Ω*σ + 3)) (h2 : n2 ≤ (2*(Ω*σ)+2) * (3*N + (Ω*(c+2) + 2)))
    (h3 : n3 ≤ 3*N) (h4 : n4 ≤ 3*N) (h5 : n5 ≤ Ω * (4*(Ω*σ)+2)) (h6 : n6 ≤ Ω*σ)
    (h7 : n7 ≤ (2*(Ω*σ)+2)*(3*N)) :
    n1+n2+n3+n4+n5+n6+n7+1 ≤ (30*σ + 2*σ*c + 2*c + 40) * Ω^2 * N := by
  have hΩΩ : Ω ≤ Ω*Ω := Nat.le_mul_of_pos_left Ω hΩ
  have q1 : N ≤ Ω*Ω*N := Nat.le_mul_of_pos_left N (Nat.mul_pos hΩ hΩ)
  have q2 : Ω*N ≤ Ω*Ω*N := Nat.mul_le_mul_right N hΩΩ
  have q4 : Ω*Ω ≤ Ω*Ω*N := Nat.le_mul_of_pos_right _ hN
  have q3 : Ω ≤ Ω*Ω*N := le_trans hΩΩ q4
  have q5 : 1 ≤ Ω*Ω*N := le_trans hΩ q3
  have a1 : σ*(Ω*N) ≤ σ*(Ω*Ω*N) := Nat.mul_le_mul_left σ q2
  have a2 : σ*(Ω*Ω) ≤ σ*(Ω*Ω*N) := Nat.mul_le_mul_left σ q4
  have a3 : σ*Ω ≤ σ*(Ω*Ω*N) := Nat.mul_le_mul_left σ q3
  have a4 : σ*c*(Ω*Ω) ≤ σ*c*(Ω*Ω*N) := Nat.mul_le_mul_left (σ*c) q4
  have a5 : c*Ω ≤ c*(Ω*Ω*N) := Nat.mul_le_mul_left c q3
  have e1 : N * (Ω*σ + 3) = σ*(Ω*N) + 3*N := by ring
  have e2 : (2*(Ω*σ)+2) * (3*N + (Ω*(c+2) + 2)) =
      6*(σ*(Ω*N)) + 2*(σ*c*(Ω*Ω)) + 4*(σ*(Ω*Ω)) + 4*(σ*Ω) + 6*N + 2*(c*Ω) + 4*Ω + 4 := by ring
  have e5 : Ω * (4*(Ω*σ)+2) = 4*(σ*(Ω*Ω)) + 2*Ω := by ring
  have e6 : Ω*σ = σ*Ω := by ring
  have e7 : (2*(Ω*σ)+2)*(3*N) = 6*(σ*(Ω*N)) + 6*N := by ring
  have e : (30*σ + 2*σ*c + 2*c + 40) * Ω^2 * N =
      30*(σ*(Ω*Ω*N)) + 2*(σ*c*(Ω*Ω*N)) + 2*(c*(Ω*Ω*N)) + 40*(Ω*Ω*N) := by ring
  rw [e1] at h1; rw [e2] at h2; rw [e5] at h5; rw [e6] at h6; rw [e7] at h7; rw [e]
  generalize σ*(Ω*Ω*N) = X1 at *
  generalize σ*c*(Ω*Ω*N) = X2 at *
  generalize c*(Ω*Ω*N) = X3 at *
  generalize Ω*Ω*N = Q at *
  generalize σ*(Ω*N) = m1 at *
  generalize σ*(Ω*Ω) = m2 at *
  generalize σ*Ω = m3 at *
  generalize σ*c*(Ω*Ω) = m4 at *
  generalize c*Ω = m5 at *
  omega

theorem wide_gen {R₁ c₁ R₂ c₂ Ra Rb d : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hRa : R₁ + 1 ≤ Ra) (hRb : R₂ ≤ Rb) (hR₂ : 1 ≤ R₂) (hda : Ra*c₁ = d+1) (hdb : Rb*c₂ = d+1)
    (Wd : Prog R₁) (ρ : Fin R₁) (P : Prog R₂) :
    ∃ (M : Machine) (A B : ℕ),
      ∀ (x τ : List Bool) (sw : St R₁) (tw : ℕ) (s' : St R₂) (t : ℕ),
        Exec x (c₁ * logBudget x.length) Wd (initSt x τ) sw tw →
        sw.cat = τ → sw.out = [] →
        logBudget x.length ≤ sw.reg ρ →
        Exec x (c₂ * sw.reg ρ) P (initSt x τ) s' t →
        ∃ t', t' ≤ A * (sw.reg ρ + 1) ^ 2 * (t + tw + x.length + 2) ∧
          (∃ cfg, M.run x τ t' = some cfg ∧ cfg.state = none ∧
            cfg.catalyst = s'.cat ∧ cfg.output = s'.out) ∧
          M.workBound x τ t' (B * sw.reg ρ) := by
  have hRa' : R₁ ≤ Ra := by omega
  let ρ' : Fin Ra := Fin.castLE hRa' ρ
  let u : Fin Ra := ⟨R₁, by omega⟩
  have hne : ρ' ≠ u := by
    intro h
    have h' := congrArg Fin.val h
    simp only [ρ', u, Fin.val_castLE] at h'
    have := ρ.isLt
    omega
  let r0 : Fin Ra := ⟨0, by omega⟩
  let r0' : Fin Rb := ⟨0, by omega⟩
  let P1 : Prog Ra := .seq (I2code r0) (.seq (liftProg hRa' Wd) (Pre ρ' u c₁))
  let P2 : Prog Rb := .seq (I2code r0') (liftProg hRb P)
  let g : ℕ := 4 + plen P1
  let C1 : List (AI d) := compile Ra c₁ P1 4
  let G1 : List (AI d) := [.test notCo (g+3), .prim .catL, .jmp g, .test pEnd (g+6),
    .prim .inR, .jmp (g+3)]
  let G2 : List (AI d) := extLoop Ra c₁ ρ' (g+6)
  let G3 : List (AI d) := [.sweep wipeF 0]
  let C2 : List (AI d) := compile Rb c₂ P2 (g+13)
  let code : List (AI d) := I1 ++ (C1 ++ (G1 ++ (G2 ++ (G3 ++ C2))))
  have hI1 : (I1 : List (AI d)).length = 4 := rfl
  have hC1 : C1.length = plen P1 := compile_length c₁ _ _
  have hG1 : G1.length = 6 := rfl
  have hG2 : G2.length = 6 := rfl
  have hG3 : G3.length = 1 := rfl
  have hC2 : C2.length = plen P2 := compile_length c₂ _ _
  have hlen : code.length = g + 13 + plen P2 := by
    simp only [code, List.length_append, hI1, hC1, hG1, hG2, hG3, hC2, g]; omega
  have h0 : code[0]? = some (.sweep cntF 0) := by simp [code, I1]
  have h1 : code[1]? = some (.test pEnd 4) := by simp [code, I1]
  have h2 : code[2]? = some (.prim .inR) := by simp [code, I1]
  have h3 : code[3]? = some (.jmp 0) := by simp [code, I1]
  have hsegC1 : Seg code 4 C1 := seg_at I1 C1 _ 4 hI1 code rfl
  have hsegG1 : Seg code g G1 := seg_at (I1 ++ C1) G1 (G2 ++ (G3 ++ C2)) g
    (by simp only [List.length_append, hI1, hC1, g]) code (by simp [code])
  have hsegG2 : Seg code (g+6) G2 := seg_at (I1 ++ C1 ++ G1) G2 (G3 ++ C2) (g+6)
    (by simp only [List.length_append, hI1, hC1, hG1, g]) code (by simp [code])
  have hsegG3 : Seg code (g+12) G3 := seg_at (I1 ++ C1 ++ G1 ++ G2) G3 C2 (g+12)
    (by simp only [List.length_append, hI1, hC1, hG1, hG2, g]) code (by simp [code])
  have hsegC2 : Seg code (g+13) C2 := seg_at (I1 ++ C1 ++ G1 ++ G2 ++ G3) C2 [] (g+13)
    (by simp only [List.length_append, hI1, hC1, hG1, hG2, hG3, g]) code (by simp [code])
  have g0 : code[g]? = some (.test notCo (g+3)) := by simpa [G1] using hsegG1.2 0 (by simp [G1])
  have g1 : code[g+1]? = some (.prim .catL) := by simpa [G1] using hsegG1.2 1 (by simp [G1])
  have g2 : code[g+2]? = some (.jmp g) := by simpa [G1] using hsegG1.2 2 (by simp [G1])
  have g3 : code[g+3]? = some (.test pEnd (g+3+3)) := by
    simpa [G1] using hsegG1.2 3 (by simp [G1])
  have g4 : code[g+3+1]? = some (.prim .inR) := by simpa [G1] using hsegG1.2 4 (by simp [G1])
  have g5 : code[g+3+2]? = some (.jmp (g+3)) := by simpa [G1] using hsegG1.2 5 (by simp [G1])
  have g12 : code[g+12]? = some (.sweep wipeF 0) := hsegG3.sing.1
  refine ⟨mkMachine code, 30*(6*d+17) + 2*(6*d+17)*c₁ + 2*c₁ + 40, 3*(d+3), ?_⟩
  intro x τ sw tw s' t hEw hcat hout hω hEP
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = sw.reg ρ := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Nat.size (x.length+2) := ⟨_, rfl⟩
  rw [logBudget_eq, ← hℓdef] at hEw hω
  rw [← hωdef] at hω hEP ⊢
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef, Nat.succ_le_iff, Nat.lt_size]; omega
  have hω1 : 1 ≤ ω := le_trans hℓ1 hω
  have hxℓ : x.length + 2 < 2^ℓ := by rw [hℓdef]; exact Nat.lt_size_self _
  have hw1 : x.length + 2 < 2^(c₁*ℓ) := lt_of_lt_of_le hxℓ
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left ℓ hc₁))
  have hw2 : x.length + 2 < 2^(c₂*ω) := lt_of_lt_of_le hxℓ
    (Nat.pow_le_pow_right (by norm_num) (le_trans hω (Nat.le_mul_of_pos_left ω hc₂)))
  have hB0 : (0:ℕ) < (d+3)*(ω+2) := by positivity
  have hmono : (d+3)*(ℓ+2) ≤ (d+3)*(ω+2) := Nat.mul_le_mul_left _ (by omega)
  -- phase 0: counter initialisation at track length ℓ
  obtain ⟨T1, n1, hn1, hr1, hCnt1⟩ := init_loop (R := Ra) (x := x) (τ := τ) h0 h1 h2 h3
    (by omega) (x.length+1) 0 (fun _ => false) (by omega)
    (by rw [Nat.size_zero]; exact cntRep_zero)
  rw [← hℓdef] at hn1 hr1 hCnt1
  -- phase 1: the width program followed by `Pre`
  obtain ⟨S1, hE1, hSm1⟩ := lift_exec hRa' hEw (initSt x τ) (Sm_init hRa' x τ)
  have hS1ρ : S1.reg ρ' = ω := by rw [hωdef]; exact hSm1.1 ρ
  obtain ⟨S2, tp, hEp, htp, hρ2, hfr2⟩ := pre_exec (x := x) (w := c₁*ℓ) ρ' u hne c₁ ℓ ω hc₁ rfl
    S1 hS1ρ hω
  have hE1all := start_exec r0 rfl x τ (c₁*ℓ) hw1 (Exec.seq hE1 hEp)
  have hreg0 : (uSt r0 x.length τ (x.length+1)).reg = fun _ => 0 := by
    funext r; simp [uSt]
  have hR1 : Rep (d := d) Ra c₁ ℓ (uSt r0 x.length τ (x.length+1)).reg T1 := by
    rw [hreg0]; exact cnt_to_rep hda hCnt1
  obtain ⟨T2, n2, hn2, hr2, hRep2, hi2, hc2⟩ := sim (code := code) (x := x) hda hc₁ hℓ1 rfl
    hE1all 4 T1 hsegC1 hR1 (by simp [uSt]) (by simp [uSt])
  have hS2cat : S2.cat = τ := hfr2.2.2.1.trans (hSm1.2.2.2.1.trans hcat)
  have hS2out : S2.out = [] := hfr2.2.2.2.trans (hSm1.2.2.2.2.trans hout)
  have hS2ch : S2.ch ≤ tw := by
    have := exec_ch hE1
    have e1 : S2.ch = S1.ch := hfr2.2.1
    have e0 : (initSt x τ : St Ra).ch = 0 := rfl
    omega
  -- glue 1: home the catalytic head, move the input head to the right end
  have hr3 := cat_home (R := Ra) (x := x) g0 g1 g2 (by omega) ((d+3)*(ω+2)) hB0 S2.ch S2 T2 rfl
    hi2 hc2
  let S3 : St Ra := { S2 with ch := 0 }
  have hr4 := in_end (R := Ra) (x := x) g3 g4 g5 (by omega) ((d+3)*(ω+2)) hB0
    (x.length + 1 - S2.ih) S3 T2 (by simp only [S3]; omega) (by simp only [S3]; omega)
  let S4 : St Ra := { S3 with ih := x.length + 1 }
  -- glue 2: grow the tracks from ℓ to ω
  have hRep4 : Rep (d := d) Ra c₁ ℓ S4.reg T2 := hRep2
  obtain ⟨S5, T3, n5, hn5, hr5, hRep5, hfr5⟩ := ext_loop (x := x) hda hc₁ ρ' hsegG2 (ω - ℓ) ℓ S4 T2
    hℓ1 hRep4 hρ2 (by simp only [S4]; omega) (by simp only [S4, S3]; omega)
  have eω : ℓ + (ω - ℓ) = ω := by omega
  rw [eω] at hn5 hr5 hRep5
  have hS5ih : S5.ih = x.length + 1 := hfr5.1
  have hS5ch : S5.ch = 0 := hfr5.2.1
  have hS5cat : S5.cat = τ := hfr5.2.2.1.trans hS2cat
  have hS5out : S5.out = [] := hfr5.2.2.2.trans hS2out
  -- glue 3: wipe the data, re-reading the tape with the second shape
  have hr6 := sweep_gen (x := x) (sp := wipeF) (j := 0) S5 T3 S5.reg g12 (by omega) hRep5
    (by omega) (by omega)
  have ebr : (wipeF (d := d)).br (qs (wipeF (d := d)) T3 (ω+1)) = true := rfl
  rw [ebr] at hr6; simp only [if_true] at hr6
  have hRep6 : Rep (d := d) Rb c₂ ω (fun _ => 0) (mix (wipeF (d := d)) T3 (ω+1)) :=
    wipe_rep hdb hRep5
  have e6 : cfgAt code (g+12+1) S5 (mix (wipeF (d := d)) T3 (ω+1)) =
      cfgAt code (g+13) (uSt r0' x.length τ (x.length+1)) (mix (wipeF (d := d)) T3 (ω+1)) := by
    simp [cfgAt, uSt, hS5ih, hS5ch, hS5cat, hS5out]
  rw [e6] at hr6
  -- phase 2: the main program at track length ω
  obtain ⟨S6, hE2, hSm2⟩ := lift_exec hRb hEP (initSt x τ) (Sm_init hRb x τ)
  have hE2all := start_exec r0' rfl x τ (c₂*ω) hw2 hE2
  have hreg0' : (uSt r0' x.length τ (x.length+1)).reg = fun _ => 0 := by
    funext r; simp [uSt]
  have hR6 : Rep (d := d) Rb c₂ ω (uSt r0' x.length τ (x.length+1)).reg
      (mix (wipeF (d := d)) T3 (ω+1)) := by
    rw [hreg0']; exact hRep6
  obtain ⟨T5, n7, hn7, hr7, -, hi7, hc7⟩ := sim (code := code) (x := x) hdb hc₂ hω1 rfl
    hE2all (g+13) _ hsegC2 hR6 (by simp [uSt]) (by simp [uSt])
  have hhalt := step_halt (x := x) S6 T5 (show g + 13 + plen P2 ≤ code.length by omega)
    (by rw [← hlen]; simp) hi7 hc7
  have hall := (((((((hr1.mono hmono).trans (hr2.mono hmono)).trans hr3).trans hr4).trans
    hr5).trans hr6).trans hr7).trans (RunsTo.single hhalt (by simp [cfgAt, hB0]) (by simp [hB0]))
  have hinit : cfgAt code 0 (sk (R := Ra) τ 0) (fun _ => false) =
      ⟨some (⟨0, by omega⟩, .start), 0, 0, 0, fun _ => false, τ, []⟩ := by
    simp [cfgAt, sk, tgt]
  rw [hinit] at hall
  refine ⟨_, ?_, ⟨_, by rw [run_eq_iter, hall.1]; rfl, rfl, hSm2.2.2.2.1, hSm2.2.2.2.2⟩, ?_⟩
  · have hsℓ : sweepTime d ℓ ≤ (ω+1)*(6*d+17) :=
      le_trans (sweepTime_mono d hω) (sweepTime_le d ω)
    have hsω : sweepTime d ω ≤ (ω+1)*(6*d+17) := sweepTime_le d ω
    have htp' : tp ≤ (ω+1)*(c₁+2) + 2 :=
      le_trans htp (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2)
    apply final_arith (6*d+17) c₁ (ω+1) (t + tw + x.length + 2) n1 n2 (3*S2.ch+1)
      (3*(x.length + 1 - S2.ih)+1) n5 (sweepTime d ω) n7 (by omega) (by omega)
    · exact le_trans hn1 (Nat.mul_le_mul (by omega) (by omega))
    · exact le_trans hn2 (Nat.mul_le_mul (by omega) (by omega))
    · omega
    · omega
    · exact le_trans hn5 (Nat.mul_le_mul (by omega) (by omega))
    · exact hsω
    · exact le_trans hn7 (Nat.mul_le_mul (by omega) (by omega))
  · intro k hk cfg hrun
    rw [run_eq_iter] at hrun
    obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp hrun
    have h4 : h.wh < (d+3)*(ω+2) := hall.2 k hk h hh
    show h.wh < 3*(d+3)*ω
    have := bound_arith d ω hω1
    omega

end WideC

theorem solution (R₁ c₁ R₂ c₂ : ℕ) (hR₁ : 1 ≤ R₁) (hc₁ : 1 ≤ c₁) (hR₂ : 1 ≤ R₂)
    (hc₂ : 1 ≤ c₂) (Wd : CatalyticMatching.Impl.Prog R₁) (ρ : Fin R₁)
    (P : CatalyticMatching.Impl.Prog R₂) :
    ∃ (M : CatalyticMatching.General.Machine) (A B : ℕ),
      ∀ (x τ : List Bool) (sw : CatalyticMatching.Impl.St R₁) (tw : ℕ)
        (s' : CatalyticMatching.Impl.St R₂) (t : ℕ),
        CatalyticMatching.Impl.Exec x (c₁ * CatalyticMatching.General.logBudget x.length) Wd
          (CatalyticMatching.Impl.initSt x τ) sw tw →
        sw.cat = τ → sw.out = [] →
        CatalyticMatching.General.logBudget x.length ≤ sw.reg ρ →
        CatalyticMatching.Impl.Exec x (c₂ * sw.reg ρ) P
          (CatalyticMatching.Impl.initSt x τ) s' t →
        ∃ t', t' ≤ A * (sw.reg ρ + 1) ^ 2 * (t + tw + x.length + 2) ∧
          (∃ cfg, M.run x τ t' = some cfg ∧ cfg.state = none ∧
            cfg.catalyst = s'.cat ∧ cfg.output = s'.out) ∧
          M.workBound x τ t' (B * sw.reg ρ) := by
  have hpos : 0 < (R₁+1) * (R₂*c₂) * c₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos R₁) (Nat.mul_pos hR₂ hc₂)) hc₁
  have hsh : (R₁+1) * (c₁*R₂) * c₂ = (R₁+1) * (R₂*c₂) * c₁ := by ring
  exact WideC.wide_gen (Ra := (R₁+1) * (R₂*c₂)) (Rb := (R₁+1) * (c₁*R₂))
    (d := (R₁+1) * (R₂*c₂) * c₁ - 1) hc₁ hc₂
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos hR₂ hc₂))
    (le_trans (Nat.le_mul_of_pos_left R₂ hc₁) (Nat.le_mul_of_pos_left _ (Nat.succ_pos R₁)))
    hR₂ (by omega) (by omega) Wd ρ P
