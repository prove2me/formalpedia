-- Prove2me | solution 1 for Atlas500.B.fp_tuple2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:56:31.371974+00:00
-- url     : https://prove2.me/submissions/11189e6d-0fa8-45d4-86b8-09bb8562d5bb

import Mathlib
import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

/-! ===== Solutions.Atlas_tm_sequencing ===== -/

/-! # Deterministic step calculus and sequencing for Atlas machines

The Atlas output stream is write-only, so a machine cannot read what an earlier
machine printed. Sequencing is still possible when the second stage does not need
the first stage's printed bits: the composite emits the concatenation of the two
output streams. This file provides the calculus and that composition. -/

namespace AtlasTMSeq
open Atlas500.B

def zeros : ℕ → Bool := fun _ => false

/-- The symbols under the heads. -/
def rd {M : TM} (c : Config M) : Fin (M.tapes+1) → Fin (M.symbols+3) :=
  fun i => c.cells i (c.head i)

/-- One deterministic step, or `none` when the machine halts. -/
def stepCfg {M : TM} (c : Config M) : Option (Config M) :=
  match M.table c.q (rd c) false with
  | .halt => none
  | .step next wr mv out => some
      { q := next
        head := fun i => match mv i with
          | .left => c.head i - 1 | .stay => c.head i | .right => c.head i + 1
        cells := fun i j => if j = c.head i then wr i else c.cells i j
        revOutput := out.toList ++ c.revOutput }

theorem cfg_ext {M : TM} {c d : Config M} (hq : c.q = d.q) (hh : c.head = d.head)
    (hc : c.cells = d.cells) (ho : c.revOutput = d.revOutput) : c = d := by
  cases c; cases d; simp_all

def halted {M : TM} (c : Config M) : Prop := stepCfg c = none

def iterCfg {M : TM} : ℕ → Config M → Option (Config M)
  | 0, c => some c
  | k+1, c => (stepCfg c).bind (iterCfg k)

theorem sim_succ (M : TM) (t : ℕ) (c : Config M) :
    sim M (t+1) zeros c = (match stepCfg c with
      | none => some c.revOutput.reverse
      | some c' => sim M t zeros c') := by
  show (match M.table c.q (rd c) (zeros 0) with
      | .halt => some c.revOutput.reverse
      | .step next wr mv out => sim M t (fun j => zeros (j+1)) _) = _
  cases h : M.table c.q (rd c) false with
  | halt => simp only [stepCfg, h, zeros]
  | step next wr mv out => simp only [stepCfg, h, zeros]; rfl

theorem sim_zero (M : TM) (c : Config M) : sim M 0 zeros c = none := rfl

theorem sim_halt {M : TM} {c : Config M} (h : halted c) (t : ℕ) :
    sim M (t+1) zeros c = some c.revOutput.reverse := by
  rw [sim_succ, h]

/-- A finished run reaches a halting configuration. -/
theorem reach_halt (M : TM) : ∀ (t : ℕ) (c : Config M) (o : Word),
    sim M t zeros c = some o → ∃ k c', iterCfg k c = some c' ∧ halted c' ∧
      c'.revOutput.reverse = o ∧ k < t := by
  intro t
  induction t with
  | zero => intro c o h; simp [sim_zero] at h
  | succ t ih =>
    intro c o h
    rw [sim_succ] at h
    cases hs : stepCfg c with
    | none =>
      rw [hs] at h
      simp only at h
      exact ⟨0, c, rfl, hs, Option.some_injective _ h, Nat.succ_pos t⟩
    | some c' =>
      rw [hs] at h
      obtain ⟨k, c'', hk, hh, ho, hlt⟩ := ih c' o h
      exact ⟨k+1, c'', by simp [iterCfg, hs, hk], hh, ho, by omega⟩

theorem sim_of_iter (M : TM) : ∀ (k : ℕ) (c c' : Config M), iterCfg k c = some c' →
    ∀ (t : ℕ) (o : Word), sim M t zeros c' = some o → sim M (k+t) zeros c = some o := by
  intro k
  induction k with
  | zero => intro c c' h t o ho; simpa using (Option.some_injective _ h) ▸ ho
  | succ k ih =>
    intro c c' h t o ho
    simp only [iterCfg] at h
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some d =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      rw [show k+1+t = (k+t)+1 by omega, sim_succ, hs]
      exact ih d c' h t o ho

theorem stepCfg_prefix {M : TM} (c : Config M) (p : Word) :
    stepCfg { c with revOutput := c.revOutput ++ p } =
      (stepCfg c).map (fun d => { d with revOutput := d.revOutput ++ p }) := by
  have hrd : rd { c with revOutput := c.revOutput ++ p } = rd c := rfl
  simp only [stepCfg, hrd]
  cases M.table c.q (rd c) false with
  | halt => rfl
  | step next wr mv out => simp [List.append_assoc]

theorem sim_mono (M : TM) : ∀ (n : ℕ) (c : Config M) (o : Word), sim M n zeros c = some o →
    ∀ e, sim M (n+e) zeros c = some o := by
  intro n
  induction n with
  | zero => intro c o h; simp [sim_zero] at h
  | succ n ih =>
    intro c o h e
    rw [sim_succ] at h
    rw [Nat.add_right_comm, sim_succ]
    cases hs : stepCfg c with
    | none => rw [hs] at h; exact h
    | some d => rw [hs] at h; exact ih d o h e

/-- Output already printed is carried through a run unchanged. -/
theorem sim_prefix (M : TM) : ∀ (t : ℕ) (c : Config M) (o p : Word),
    sim M t zeros c = some o →
    sim M t zeros { c with revOutput := c.revOutput ++ p } = some (p.reverse ++ o) := by
  intro t
  induction t with
  | zero => intro c o p h; simp [sim_zero] at h
  | succ t ih =>
    intro c o p h
    rw [sim_succ] at h
    rw [sim_succ, stepCfg_prefix]
    cases hs : stepCfg c with
    | none =>
      rw [hs] at h
      simp only at h ⊢
      rw [← Option.some_injective _ h]
      simp
    | some d =>
      rw [hs] at h
      simp only [Option.map_some] at *
      exact ih d o p h

theorem iterCfg_add {M : TM} : ∀ (k n : ℕ) (c d e : Config M), iterCfg k c = some d →
    iterCfg n d = some e → iterCfg (k+n) c = some e := by
  intro k
  induction k with
  | zero => intro n c d e h1 h2; simp only [iterCfg] at h1; rw [← Option.some_injective _ h1] at h2
            simpa using h2
  | succ k ih =>
    intro n c d e h1 h2
    simp only [iterCfg] at h1 ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h1; simp at h1
    | some f =>
      rw [hs] at h1; simp only [Option.bind_some] at h1 ⊢
      rw [show k+1+n = (k+n)+1 by omega]
      simp only [iterCfg, hs, Option.bind_some]
      exact ih n f d e h1 h2

/-! ## Sequencing two machines with the same tapes and alphabet -/

/-- A transition table with a fixed alphabet and tape count. -/
abbrev Tbl (q s t : ℕ) := Fin (q+1) → (Fin (t+1) → Fin (s+3)) → Bool →
  Action (Fin (q+1)) (Fin (s+3)) (Fin (t+1))

abbrev mk (q s t : ℕ) (T : Tbl q s t) : TM := ⟨q, s, t, T⟩

variable {q₁ q₂ s t : ℕ}

/-- Run `T₁`; where it would halt, continue with `T₂` on the tapes it left. -/
def seqT (T₁ : Tbl q₁ s t) (T₂ : Tbl q₂ s t) : Tbl (q₁+1+q₂) s t :=
  fun i reads coin =>
    Fin.addCases (motive := fun _ => Action (Fin (q₁+1+q₂+1)) (Fin (s+3)) (Fin (t+1)))
      (fun a : Fin (q₁+1) => match T₁ a reads coin with
        | .halt => .step (Fin.natAdd (q₁+1) (0 : Fin (q₂+1))) reads (fun _ => .stay) none
        | .step n w m o => .step (Fin.castAdd (q₂+1) n) w m o)
      (fun b : Fin (q₂+1) => match T₂ b reads coin with
        | .halt => .halt
        | .step n w m o => .step (Fin.natAdd (q₁+1) n) w m o) i

def lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    Config (mk (q₁+1+q₂) s t (seqT T₁ T₂)) :=
  ⟨Fin.castAdd (q₂+1) c.q, c.head, c.cells, c.revOutput⟩

def lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    Config (mk (q₁+1+q₂) s t (seqT T₁ T₂)) :=
  ⟨Fin.natAdd (q₁+1) c.q, c.head, c.cells, c.revOutput⟩

/-- The handover configuration: `T₂` starts in its initial state on the tapes
`T₁` left, with the output printed so far kept. -/
def handover {T₂ : Tbl q₂ s t} {M : TM} (c : Config M) (h : M.tapes = t) (hs : M.symbols = s) :
    Config (mk q₂ s t T₂) :=
  ⟨0, fun i => c.head (h ▸ i), fun i j => hs ▸ c.cells (h ▸ i) j, c.revOutput⟩

@[simp] theorem lift₁_q {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    (lift₁ (T₂ := T₂) c).q = Fin.castAdd (q₂+1) c.q := rfl
@[simp] theorem lift₂_q {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    (lift₂ (T₁ := T₁) c).q = Fin.natAdd (q₁+1) c.q := rfl
@[simp] theorem lift₁_rd {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    rd (lift₁ (T₂ := T₂) c) = rd c := rfl
@[simp] theorem lift₂_rd {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    rd (lift₂ (T₁ := T₁) c) = rd c := rfl

theorem step_lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    stepCfg (lift₁ (T₂ := T₂) c) = match stepCfg c with
      | some d => some (lift₁ d)
      | none => some (lift₂ (T₁ := T₁) ⟨0, c.head, c.cells, c.revOutput⟩) := by
  simp only [stepCfg, lift₁_q, lift₁_rd]
  rw [show (seqT T₁ T₂) (Fin.castAdd (q₂+1) c.q) (rd c) false =
    (match T₁ c.q (rd c) false with
      | .halt => .step (Fin.natAdd (q₁+1) (0 : Fin (q₂+1))) (rd c) (fun _ => .stay) none
      | .step n w m o => .step (Fin.castAdd (q₂+1) n) w m o) from by
    simp only [seqT, Fin.addCases_left]]
  cases h : T₁ c.q (rd c) false with
  | halt =>
    simp only [h, lift₁, lift₂]
    refine congrArg some ?_
    simp only [Config.mk.injEq, true_and, and_true]
    refine ⟨?_, rfl⟩
    funext i j
    by_cases hj : j = c.head i
    · simp [hj, rd]
    · simp [hj]
  | step n w m o => simp only [h]; rfl

theorem step_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    stepCfg (lift₂ (T₁ := T₁) c) = (stepCfg c).map lift₂ := by
  simp only [stepCfg, lift₂_q, lift₂_rd]
  rw [show (seqT T₁ T₂) (Fin.natAdd (q₁+1) c.q) (rd c) false =
    (match T₂ c.q (rd c) false with
      | .halt => .halt
      | .step n w m o => .step (Fin.natAdd (q₁+1) n) w m o) from by
    simp only [seqT, Fin.addCases_right]]
  cases h : T₂ c.q (rd c) false with
  | halt => simp only [h]; rfl
  | step n w m o => simp only [h]; rfl

/-- The second stage runs exactly as it would alone. -/
theorem sim_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (n : ℕ) (c : Config (mk q₂ s t T₂)),
      sim (mk (q₁+1+q₂) s t (seqT T₁ T₂)) n zeros (lift₂ (T₁ := T₁) c)
        = sim (mk q₂ s t T₂) n zeros c := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    rw [sim_succ, sim_succ, step_lift₂]
    cases hs : stepCfg c with
    | none => simp only [hs, Option.map_none]; rfl
    | some d => simp only [hs, Option.map_some]; exact ih d

/-- The first stage runs exactly as it would alone, then hands over. -/
theorem iter_lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t T₁)), iterCfg k c = some d →
      iterCfg k (lift₁ (T₂ := T₂) c) = some (lift₁ d) := by
  intro k
  induction k with
  | zero => intro c d h; simpa [iterCfg] using congrArg (Option.map lift₁) h
  | succ k ih =>
    intro c d h
    simp only [iterCfg] at h ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some e =>
      rw [hs] at h; simp only [Option.bind_some] at h
      rw [step_lift₁, hs]
      simpa using ih e d h

/-- **Sequencing.** If the first machine reaches a halt after `k` steps, the
composite hands over to the second machine, whose output is appended. -/
theorem seq_run {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁))
    (k : ℕ) (d : Config (mk q₁ s t T₁)) (hk : iterCfg k c = some d) (hh : halted d)
    (n : ℕ) (o : Word)
    (h₂ : sim (mk q₂ s t T₂) n zeros ⟨0, d.head, d.cells, []⟩ = some o) :
    sim (mk (q₁+1+q₂) s t (seqT T₁ T₂)) (k + 1 + n) zeros (lift₁ (T₂ := T₂) c)
      = some (d.revOutput.reverse ++ o) := by
  have hstep : iterCfg (k+1) (lift₁ (T₂ := T₂) c) =
      some (lift₂ (T₁ := T₁) (T₂ := T₂) ⟨0, d.head, d.cells, d.revOutput⟩) := by
    have h1 := iter_lift₁ (T₂ := T₂) k c d hk
    have h2 : iterCfg 1 (lift₁ (T₂ := T₂) d) =
        some (lift₂ (T₁ := T₁) (T₂ := T₂) ⟨0, d.head, d.cells, d.revOutput⟩) := by
      have hh' : stepCfg d = none := hh
      simp only [iterCfg, step_lift₁, hh']
      rfl
    exact iterCfg_add k 1 _ _ _ h1 h2
  refine sim_of_iter _ (k+1) _ _ hstep n _ ?_
  rw [sim_lift₂]
  have := sim_prefix (mk q₂ s t T₂) n ⟨0, d.head, d.cells, []⟩ o d.revOutput h₂
  simpa using this

/-! ## Running a machine on a chosen subset of the tapes

`remapT σ τ T` runs `T` with its tape `i` stored at tape `σ i`, leaving every
other tape untouched. `τ` is the partial inverse of `σ`. -/

def remapT {t₂ : ℕ} (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (T : Tbl q₁ s t₂) : Tbl q₁ s t :=
  fun i reads coin => match T i (fun k => reads (σ k)) coin with
    | .halt => .halt
    | .step n w m o =>
        .step n (fun k => match τ k with | some a => w a | none => reads k)
                (fun k => match τ k with | some a => m a | none => .stay) o

variable {t₂ : ℕ} {σ : Fin (t₂+1) → Fin (t+1)} {τ : Fin (t+1) → Option (Fin (t₂+1))}
  {T : Tbl q₁ s t₂}

/-- The remapped configuration stores `c`'s tapes at the `σ`-images. -/
structure Mirrors (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (T : Tbl q₁ s t₂) (c : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))) :
    Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  out : C.revOutput = c.revOutput

/-- Tapes outside the image of `σ` are not disturbed. -/
def Frozen (σ : Fin (t₂+1) → Fin (t+1)) {M M' : TM} (hM : M.tapes = t) (hM' : M'.tapes = t)
    (C : Config M) (D : Config M') : Prop :=
  ∀ k : Fin (t+1), (∀ i, σ i ≠ k) → D.head (hM' ▸ k) = C.head (hM ▸ k) ∧
    ∀ j, (D.cells (hM' ▸ k) j).val = (C.cells (hM ▸ k) j).val

theorem rd_mirror (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q₁ s t₂ T)}
    {C : Config (mk q₁ s t (remapT σ τ T))} (h : Mirrors σ τ T c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k; simp only [rd]; rw [h.head k, h.cells k]

theorem table_remap {c : Config (mk q₁ s t₂ T)} {C : Config (mk q₁ s t (remapT σ τ T))}
    (hτ : ∀ i, τ (σ i) = some i) (h : Mirrors σ τ T c C) :
    remapT σ τ T C.q (rd C) false =
      match T c.q (rd c) false with
      | .halt => .halt
      | .step n w m o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => m a | none => .stay) o := by
  simp only [remapT, h.state, rd_mirror hτ h]

theorem step_remap_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q₁ s t₂ T)}
    {C : Config (mk q₁ s t (remapT σ τ T))} (h : Mirrors σ τ T c C) (hc : stepCfg c = none) :
    stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_remap hτ h]
  cases hT : T c.q (rd c) false with
  | halt => rfl
  | step n w m o => rw [hT] at hc; simp at hc

theorem step_remap_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    {c d : Config (mk q₁ s t₂ T)} {C : Config (mk q₁ s t (remapT σ τ T))}
    (h : Mirrors σ τ T c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ Mirrors σ τ T d D ∧ Frozen σ rfl rfl C D := by
  simp only [stepCfg] at hc
  cases hT : T c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w m o =>
    rw [hT] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    refine ⟨{ q := n
              head := fun k => match (match τ k with | some a => m a | none => Move.stay) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then
                (match τ k with | some a => w a | none => rd C k) else C.cells k j
              revOutput := o.toList ++ C.revOutput }, ?_, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [stepCfg]; rw [table_remap hτ h, hT]
    · intro i
      simp only [hτ i, h.head i]
      try cases m i <;> simp [h.head i]
    · intro i j
      simp only [hτ i, h.head i, h.cells i]
      try by_cases hj : j = c.head i <;> simp [hj]
    · simp only [h.out]
    · intro k hk
      have hτk : τ k = none := by
        cases hk' : τ k with
        | none => rfl
        | some a => exact absurd (hτ' k a hk') (hk a)
      refine ⟨by simp [hτk], fun j => ?_⟩
      by_cases hj : j = C.head k <;> simp [hj, hτk, rd]

theorem Frozen.trans {M M' M'' : TM} {h : M.tapes = t} {h' : M'.tapes = t} {h'' : M''.tapes = t}
    {C : Config M} {D : Config M'} {E : Config M''}
    (h1 : Frozen σ h h' C D) (h2 : Frozen σ h' h'' D E) : Frozen σ h h'' C E := by
  intro k hk
  exact ⟨(h2 k hk).1.trans (h1 k hk).1, fun j => ((h2 k hk).2 j).trans ((h1 k hk).2 j)⟩

theorem Frozen.refl {M : TM} {h : M.tapes = t} (C : Config M) : Frozen σ h h C C :=
  fun _ _ => ⟨rfl, fun _ => rfl⟩

/-- A whole run of the remapped machine mirrors the original and freezes the
tapes outside the image. -/
theorem iter_remap (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))),
      Mirrors σ τ T c C → iterCfg k c = some d →
      ∃ D, iterCfg k C = some D ∧ Mirrors σ τ T d D ∧ Frozen σ rfl rfl C D := by
  intro k
  induction k with
  | zero =>
    intro c d C hm hk
    simp only [iterCfg, Option.some.injEq] at hk
    subst hk
    exact ⟨C, rfl, hm, Frozen.refl C⟩
  | succ k ih =>
    intro c d C hm hk
    simp only [iterCfg] at hk
    cases hs : stepCfg c with
    | none => rw [hs] at hk; simp at hk
    | some e =>
      rw [hs] at hk; simp only [Option.bind_some] at hk
      obtain ⟨E, hE, hmE, hfE⟩ := step_remap_some hτ hτ' hm hs
      obtain ⟨D, hD, hmD, hfD⟩ := ih e d E hmE hk
      exact ⟨D, by simp only [iterCfg, hE, Option.bind_some, hD], hmD, hfE.trans hfD⟩

/-- The remapped machine prints exactly what the original prints. -/
theorem sim_remap (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) :
    ∀ (n : ℕ) (c : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))),
      Mirrors σ τ T c C →
      sim (mk q₁ s t (remapT σ τ T)) n zeros C = sim (mk q₁ s t₂ T) n zeros c := by
  intro n
  induction n with
  | zero => intro c C _; rfl
  | succ n ih =>
    intro c C hm
    rw [sim_succ, sim_succ]
    cases hs : stepCfg c with
    | none =>
      rw [step_remap_none hτ hm hs]
      simp only [hm.out]
    | some d =>
      obtain ⟨D, hD, hmD, _⟩ := step_remap_some hτ hτ' hm hs
      rw [hD]
      exact ih d D hmD

/-! ## Enlarging the tape alphabet

A machine with `s` symbols runs unchanged inside an alphabet with `s' ≥ s`
symbols: every cell holds the image of the symbol the original machine has
there, so reading back is exact. -/

def symEmb {s s' : ℕ} (h : s ≤ s') : Fin (s+3) → Fin (s'+3) := fun x => ⟨x.val, by omega⟩

def symClamp (s : ℕ) {s' : ℕ} : Fin (s'+3) → Fin (s+3) := fun x =>
  if h : x.val < s+3 then ⟨x.val, h⟩ else 0

theorem symClamp_symEmb {s s' : ℕ} (h : s ≤ s') (x : Fin (s+3)) :
    symClamp s (symEmb h x) = x := by
  have hx : ((symEmb h x).val) < s + 3 := x.isLt
  simp only [symClamp]
  rw [dif_pos hx]
  rfl

def liftSymT {s s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t) : Tbl q₁ s' t :=
  fun i reads coin => match T i (fun k => symClamp s (reads k)) coin with
    | .halt => .halt
    | .step n w m o => .step n (fun k => symEmb h (w k)) m o

structure SymMirrors {s s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t)
    (c : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head i = c.head i
  cells : ∀ i j, C.cells i j = symEmb h (c.cells i j)
  out : C.revOutput = c.revOutput

variable {s' : ℕ}

theorem table_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} {c : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) :
    liftSymT h T C.q (rd C) false =
      match T c.q (rd c) false with
      | .halt => .halt
      | .step n w m o => .step n (fun k => symEmb h (w k)) m o := by
  have hrd : (fun k => symClamp s (rd C k)) = rd c := by
    funext k
    simp only [rd]
    rw [hm.head k, hm.cells k (c.head k), symClamp_symEmb]
  simp only [liftSymT, hm.state, hrd]
  cases T c.q (rd c) false <;> rfl

theorem step_liftSym_none {h : s ≤ s'} {T : Tbl q₁ s t} {c : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) (hc : stepCfg c = none) :
    stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_liftSym hm]
  cases hT : T c.q (rd c) false with
  | halt => rfl
  | step n w m o => rw [hT] at hc; simp at hc

theorem step_liftSym_some {h : s ≤ s'} {T : Tbl q₁ s t} {c d : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ SymMirrors h T d D := by
  simp only [stepCfg] at hc
  cases hT : T c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w m o =>
    rw [hT] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    refine ⟨{ q := n
              head := fun k => match m k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then symEmb h (w k) else C.cells k j
              revOutput := o.toList ++ C.revOutput }, ?_, ⟨rfl, ?_, ?_, ?_⟩⟩
    · simp only [stepCfg]; rw [table_liftSym hm, hT]
    · intro i; cases m i <;> simp [hm.head i]
    · intro i j
      simp only [hm.head i, hm.cells i j]
      by_cases hj : j = c.head i <;> simp [hj]
    · simp only [hm.out]

theorem sim_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} :
    ∀ (n : ℕ) (c : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))),
      SymMirrors h T c C →
      sim (mk q₁ s' t (liftSymT h T)) n zeros C = sim (mk q₁ s t T) n zeros c := by
  intro n
  induction n with
  | zero => intro c C _; rfl
  | succ n ih =>
    intro c C hm
    rw [sim_succ, sim_succ]
    cases hs : stepCfg c with
    | none => rw [step_liftSym_none hm hs]; simp only [hm.out]
    | some d =>
      obtain ⟨D, hD, hmD⟩ := step_liftSym_some hm hs
      rw [hD]; exact ih d D hmD

theorem iter_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))),
      SymMirrors h T c C → iterCfg k c = some d →
      ∃ D, iterCfg k C = some D ∧ SymMirrors h T d D := by
  intro k
  induction k with
  | zero =>
    intro c d C hm hk
    simp only [iterCfg, Option.some.injEq] at hk
    subst hk
    exact ⟨C, rfl, hm⟩
  | succ k ih =>
    intro c d C hm hk
    simp only [iterCfg] at hk
    cases hs : stepCfg c with
    | none => rw [hs] at hk; simp at hk
    | some e =>
      rw [hs] at hk; simp only [Option.bind_some] at hk
      obtain ⟨E, hE, hmE⟩ := step_liftSym_some hm hs
      obtain ⟨D, hD, hmD⟩ := ih e d E hmE hk
      exact ⟨D, by simp only [iterCfg, hE, Option.bind_some, hD], hmD⟩

/-! ## The input encoding -/

/-- Blank, `false` and `true` as tape symbols, in the encoding used by `initial`. -/
def sym (s : ℕ) : Bool → Fin (s+3) := fun b => if b then 2 else 1

/-- Copy tape `0` onto tape `dst`, then put both heads back at position `0`.
State `0` copies rightwards, state `1` returns, state `2` halts. -/
def copyT (s t : ℕ) (dst : Fin (t+1)) : Tbl 2 s t :=
  fun i reads _ =>
    match i with
    | 0 =>
      if reads 0 = 0 then
        .step 1 reads (fun k => if k = 0 ∨ k = dst then .left else .stay) none
      else
        .step 0 (fun k => if k = dst then reads 0 else reads k)
          (fun k => if k = 0 ∨ k = dst then .right else .stay) none
    | 1 =>
      if reads 0 = 0 then
        .step 2 reads (fun k => if k = 0 ∨ k = dst then .right else .stay) none
      else
        .step 1 reads (fun k => if k = 0 ∨ k = dst then .left else .stay) none
    | 2 => .halt

/-- The cells of tape `0` of a fresh configuration: the input, blanks elsewhere. -/
def inputCells (s : ℕ) (w : Word) : ℤ → Fin (s+3) := fun pos =>
  if pos ≥ 0 then (match w[pos.toNat]? with | none => 0 | some b => sym s b) else 0

theorem inputCells_eq (M : TM) (w : Word) (pos : ℤ) :
    (initial M w).cells 0 pos = inputCells M.symbols w pos := by
  simp only [initial, inputCells, sym]
  by_cases h : (0 : Fin (M.tapes+1)) = 0 ∧ pos ≥ 0
  · simp only [h, if_true, if_pos h.2]
    cases hw : w[pos.toNat]? with
    | none => rfl
    | some b => cases b <;> rfl
  · have h2 : ¬ (pos ≥ 0) := by tauto
    simp [h2, h]

theorem inputCells_blank (s : ℕ) (w : Word) (pos : ℤ) (h : pos < 0 ∨ w.length ≤ pos) :
    inputCells s w pos = 0 := by
  simp only [inputCells]
  rcases h with h | h
  · simp [not_le.mpr h, Int.not_le.mpr h]
  · have hp : 0 ≤ pos := le_trans (Int.ofNat_zero_le _) h
    have : w.length ≤ pos.toNat := by omega
    simp [hp, List.getElem?_eq_none this]

theorem inputCells_ne (s : ℕ) (w : Word) (pos : ℤ) (h0 : 0 ≤ pos) (h : pos < w.length) :
    inputCells s w pos ≠ 0 := by
  have hp : pos.toNat < w.length := by omega
  simp only [inputCells, if_pos h0, List.getElem?_eq_getElem hp, sym]
  cases w[pos.toNat] <;>
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
      Nat.mod_eq_of_lt (show 2 < s+3 by omega)]


/-! ## Starting a machine inside a composite -/

theorem initial_cells_zero (M : TM) (w : Word) {k : Fin (M.tapes+1)} (hk : k ≠ 0) (j : ℤ) :
    (initial M w).cells k j = 0 := by
  simp only [initial]
  rw [if_neg (by tauto)]

@[simp] theorem initial_q (M : TM) (w : Word) : (initial M w).q = 0 := rfl
@[simp] theorem initial_head (M : TM) (w : Word) (i : Fin (M.tapes+1)) : (initial M w).head i = 0 :=
  rfl
@[simp] theorem initial_out (M : TM) (w : Word) : (initial M w).revOutput = [] := rfl

/-- A machine may be started inside a composite as soon as its input tape holds
the input, its other tapes are blank and all its heads are at `0`. -/
theorem mirrors_of_fresh {T : Tbl q₁ s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (t₂+1))} (C : Config (mk q₁ s t (remapT σ τ T))) (w : Word)
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = (initial (mk q₁ s t₂ T) w).cells 0 j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0) :
    Mirrors σ τ T (initial (mk q₁ s t₂ T) w) C := by
  refine ⟨by simpa using hq, by simpa using hhead, fun i j => ?_, by simpa using hout⟩
  by_cases hi : i = 0
  · subst hi; exact hin j
  · rw [hblank i hi j, initial_cells_zero _ w hi j]

theorem iter_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₂ s t T₂)), iterCfg k c = some d →
      iterCfg k (lift₂ (T₁ := T₁) c) = some (lift₂ d) := by
  intro k
  induction k with
  | zero => intro c d h; simpa [iterCfg] using congrArg (Option.map lift₂) h
  | succ k ih =>
    intro c d h
    simp only [iterCfg] at h ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some e =>
      rw [hs] at h; simp only [Option.bind_some] at h
      rw [step_lift₂, hs]
      simpa using ih e d h

theorem halted_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} {c : Config (mk q₂ s t T₂)}
    (h : halted c) : halted (lift₂ (T₁ := T₁) c) := by
  show stepCfg _ = none
  rw [step_lift₂]
  simp [show stepCfg c = none from h]

/-- The same input looks the same in a larger alphabet. -/
theorem symMirrors_initial {s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t) (w : Word) :
    SymMirrors h T (initial (mk q₁ s t T) w) (initial (mk q₁ s' t (liftSymT h T)) w) := by
  refine ⟨rfl, fun i => rfl, fun i j => ?_, rfl⟩
  refine Fin.val_injective ?_
  simp only [initial, symEmb]
  split_ifs with hc
  · cases hw : w[j.toNat]? with
    | none => rfl
    | some b =>
      cases b <;>
        simp [Nat.mod_eq_of_lt (show 1 < s+3 by omega), Nat.mod_eq_of_lt (show 2 < s+3 by omega),
          Nat.mod_eq_of_lt (show 1 < s'+3 by omega), Nat.mod_eq_of_lt (show 2 < s'+3 by omega)]
  · rfl

/-! ## Running a foreign machine inside a composite

Everything a reduction needs about an `FP` machine placed inside a larger
machine: it prints its own output, finishes within its own time bound, and
leaves every tape outside its own block untouched. -/

theorem foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (C : Config (mk M.states s t (remapT σ τ (liftSymT hs M.table)))) (w : Word)
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (remapT σ τ (liftSymT hs M.table)))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧
        D.revOutput.reverse = fM w ∧ Frozen σ rfl rfl C D := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  have hmC : Mirrors σ τ (liftSymT hs M.table)
      (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) C := by
    refine mirrors_of_fresh C w hq hout hhead (fun j => ?_) hblank
    rw [hin j, inputCells_eq (mk M.states s M.tapes (liftSymT hs M.table)) w j]
  obtain ⟨D, hD, hmD, hfr⟩ := iter_remap hτ hτ' n _ DL C hmC hDL
  refine ⟨n, D, le_of_lt hlt, hD, ?_, ?_, hfr⟩
  · exact step_remap_none hτ hmD (step_liftSym_none hmL hhalt)
  · rw [hmD.out, hmL.out, hoM]

end AtlasTMSeq

/-! ===== Solutions.Atlas_tm_copy ===== -/

namespace AtlasTMCopy
open Atlas500.B AtlasTMSeq

variable {s t : ℕ}

variable {dst : Fin (t+1)}

/-- A configuration of the copier: tapes `0` and `dst` have contents `c0`, `cd`
and share the head position `p`; every other tape is as in `base`. -/
def mkCfg (dst : Fin (t+1)) (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : Config (mk 2 s t (copyT s t dst)) :=
  { q := q
    head := fun k => if k = 0 ∨ k = dst then p else base.head k
    cells := fun k => if k = 0 then c0 else if k = dst then cd else base.cells k
    revOutput := base.revOutput }

@[simp] theorem rd_mkCfg_zero (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : rd (mkCfg dst q p c0 cd base) 0 = c0 p := by
  simp [rd, mkCfg]

@[simp] theorem rd_mkCfg_dst (hd : dst ≠ 0) (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : rd (mkCfg dst q p c0 cd base) dst = cd p := by
  simp [rd, mkCfg, Ne.symm hd, hd]

theorem rd_mkCfg_other {k : Fin (t+1)} (h0 : k ≠ 0) (hk : k ≠ dst) (q : Fin 3) (p : ℤ)
    (c0 cd : ℤ → Fin (s+3)) (base : Config (mk 2 s t (copyT s t dst))) :
    rd (mkCfg dst q p c0 cd base) k = base.cells k (base.head k) := by
  simp [rd, mkCfg, h0, hk]

@[simp] theorem mkCfg_q (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : (mkCfg dst q p c0 cd base).q = q := rfl

/-- One step of the copying loop. -/
theorem step_copy (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hne : c0 p ≠ 0) :
    stepCfg (mkCfg dst 0 p c0 cd base) =
      some (mkCfg dst 0 (p+1) c0 (fun j => if j = p then c0 p else cd j) base) := by
  have htab : copyT s t dst (mkCfg dst 0 p c0 cd base).q (rd (mkCfg dst 0 p c0 cd base)) false =
      .step 0 (fun k => if k = dst then c0 p else rd (mkCfg dst 0 p c0 cd base) k)
        (fun k => if k = 0 ∨ k = dst then .right else .stay) none := by
    show (if rd (mkCfg dst 0 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_neg hne]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ ?_ rfl)
  · funext k
    simp only [mkCfg]
    by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · funext k j
    simp only [mkCfg, rd]
    by_cases h0 : k = 0
    · subst h0
      by_cases hj : j = p <;> simp [hj, Ne.symm hd]
    · by_cases hk : k = dst
      · rw [hk]
        by_cases hj : j = p <;> simp [hj, hd, Ne.symm hd]
      · have hor : (k = 0 ∨ k = dst) = False := by simp [h0, hk]
        simp only [hor, if_false, if_neg h0, if_neg hk]
        by_cases hj : j = base.head k
        · rw [if_pos hj, hj]
        · rw [if_neg hj]

theorem keep_cells (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3)) (hd : dst ≠ 0)
    (base : Config (mk 2 s t (copyT s t dst))) :
    (fun k j => if j = (mkCfg dst q p c0 cd base).head k then
        rd (mkCfg dst q p c0 cd base) k else (mkCfg dst q p c0 cd base).cells k j)
      = (mkCfg dst q p c0 cd base).cells := by
  funext k j
  by_cases hj : j = (mkCfg dst q p c0 cd base).head k
  · rw [if_pos hj, hj]; rfl
  · rw [if_neg hj]

/-- Turning round at the right end. -/
theorem step_turn (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hz : c0 p = 0) :
    stepCfg (mkCfg dst 0 p c0 cd base) = some (mkCfg dst 1 (p-1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 0 p c0 cd base).q (rd (mkCfg dst 0 p c0 cd base)) false =
      .step 1 (rd (mkCfg dst 0 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .left else .stay) none := by
    show (if rd (mkCfg dst 0 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_pos hz]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 0 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

/-- One step of the return sweep. -/
theorem step_back (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hne : c0 p ≠ 0) :
    stepCfg (mkCfg dst 1 p c0 cd base) = some (mkCfg dst 1 (p-1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 1 p c0 cd base).q (rd (mkCfg dst 1 p c0 cd base)) false =
      .step 1 (rd (mkCfg dst 1 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .left else .stay) none := by
    show (if rd (mkCfg dst 1 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_neg hne]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 1 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

/-- Stepping back onto position `0` and stopping. -/
theorem step_done (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hz : c0 p = 0) :
    stepCfg (mkCfg dst 1 p c0 cd base) = some (mkCfg dst 2 (p+1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 1 p c0 cd base).q (rd (mkCfg dst 1 p c0 cd base)) false =
      .step 2 (rd (mkCfg dst 1 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .right else .stay) none := by
    show (if rd (mkCfg dst 1 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_pos hz]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 1 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

theorem halted_two (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : halted (mkCfg dst 2 p c0 cd base) := by
  show stepCfg _ = none
  simp only [stepCfg]
  rfl

/-- The prefix of `c0` copied so far. -/
def copied (c0 : ℤ → Fin (s+3)) (j : ℤ) : ℤ → Fin (s+3) :=
  fun pos => if 0 ≤ pos ∧ pos < j then c0 pos else 0

theorem copy_loop (hd : dst ≠ 0) (w : Word) (base : Config (mk 2 s t (copyT s t dst))) :
    ∀ j : ℕ, j ≤ w.length →
      iterCfg j (mkCfg dst 0 0 (inputCells s w) (copied (inputCells s w) 0) base) =
        some (mkCfg dst 0 j (inputCells s w) (copied (inputCells s w) j) base) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hstep := step_copy hd (j : ℤ) (inputCells s w) (copied (inputCells s w) j) base
      (inputCells_ne s w j (by positivity) (by exact_mod_cast Nat.lt_of_succ_le hj))
    have hc : (fun x : ℤ => if x = (j : ℤ) then inputCells s w (j : ℤ)
        else copied (inputCells s w) (j : ℤ) x) = copied (inputCells s w) ((j : ℕ) + 1 : ℕ) := by
      funext x
      simp only [copied]
      by_cases hx : x = (j : ℤ)
      · have h2 : (0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ) := by
          constructor <;> (rw [hx]; push_cast; omega)
        rw [if_pos hx, if_pos h2, hx]
      · rw [if_neg hx]
        by_cases h1 : (0:ℤ) ≤ x ∧ x < (j : ℤ)
        · have h2 : (0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ) := by
            obtain ⟨a, b⟩ := h1; push_cast at b ⊢; omega
          rw [if_pos h1, if_pos h2]
        · have h2 : ¬ ((0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ)) := by
            push_cast at h1 ⊢
            rcases Int.lt_or_le x 0 with h | h
            · omega
            · have : ¬ x < (j:ℤ) := by tauto
              omega
          rw [if_neg h1, if_neg h2]
    refine iterCfg_add j 1 _ _ _ (ih (by omega)) ?_
    simp only [iterCfg, hstep, Option.bind_some, hc]
    norm_num

theorem back_loop (hd : dst ≠ 0) (w : Word) (cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) :
    ∀ i : ℕ, i ≤ w.length →
      iterCfg i (mkCfg dst 1 ((w.length : ℤ) - 1) (inputCells s w) cd base) =
        some (mkCfg dst 1 ((w.length : ℤ) - 1 - i) (inputCells s w) cd base) := by
  intro i
  induction i with
  | zero => intro _; simp [iterCfg]
  | succ i ih =>
    intro hi
    refine iterCfg_add i 1 _ _ _ (ih (by omega)) ?_
    have hpos : (0:ℤ) ≤ (w.length : ℤ) - 1 - i := by
      have : (i : ℤ) + 1 ≤ (w.length : ℤ) := by exact_mod_cast hi
      omega
    have hlt : (w.length : ℤ) - 1 - i < w.length := by omega
    have hstep := step_back hd ((w.length : ℤ) - 1 - i) (inputCells s w) cd base
      (inputCells_ne s w _ hpos hlt)
    simp only [iterCfg, hstep, Option.bind_some]
    congr 2
    push_cast
    ring

theorem copied_full (w : Word) : copied (inputCells s w) (w.length : ℤ) = inputCells s w := by
  funext pos
  simp only [copied]
  by_cases h : (0:ℤ) ≤ pos ∧ pos < (w.length : ℤ)
  · rw [if_pos h]
  · rw [if_neg h]
    refine (inputCells_blank s w pos ?_).symm
    rcases Int.lt_or_le pos 0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

theorem copied_zero (c0 : ℤ → Fin (s+3)) : copied c0 0 = fun _ => 0 := by
  funext pos; simp only [copied]; rw [if_neg (by omega)]

/-- The copier finishes in `2|w|+2` steps with tape `dst` holding the input and
both heads back at `0`. -/
theorem copy_run (hd : dst ≠ 0) (w : Word) (base : Config (mk 2 s t (copyT s t dst))) :
    iterCfg (2*w.length + 2) (mkCfg dst 0 0 (inputCells s w) (fun _ => 0) base)
      = some (mkCfg dst 2 0 (inputCells s w) (inputCells s w) base) := by
  have h1 := copy_loop hd w base w.length le_rfl
  rw [copied_zero] at h1
  have h2 : iterCfg 1 (mkCfg dst 0 (w.length : ℤ) (inputCells s w)
      (copied (inputCells s w) (w.length : ℤ)) base)
      = some (mkCfg dst 1 ((w.length : ℤ) - 1) (inputCells s w) (inputCells s w) base) := by
    rw [copied_full]
    have hz : inputCells s w (w.length : ℤ) = 0 := inputCells_blank s w _ (Or.inr le_rfl)
    simp only [iterCfg, step_turn hd (w.length : ℤ) (inputCells s w) (inputCells s w) base hz,
      Option.bind_some]
  have h3 := back_loop hd w (inputCells s w) base w.length le_rfl
  have h4 : iterCfg 1 (mkCfg dst 1 ((w.length : ℤ) - 1 - w.length) (inputCells s w)
      (inputCells s w) base) = some (mkCfg dst 2 0 (inputCells s w) (inputCells s w) base) := by
    have hz : inputCells s w ((w.length : ℤ) - 1 - w.length) = 0 :=
      inputCells_blank s w _ (Or.inl (by omega))
    simp only [iterCfg, step_done hd _ _ _ base hz, Option.bind_some]
    congr 2
    omega
  have hA := iterCfg_add w.length 1 _ _ _ h1 h2
  have hB := iterCfg_add w.length 1 _ _ _ h3 h4
  have := iterCfg_add (w.length + 1) (w.length + 1) _ _ _ hA hB
  rw [show 2*w.length + 2 = (w.length+1) + (w.length+1) by ring]
  exact this

theorem initial_eq (hd : dst ≠ 0) (w : Word) :
    initial (mk 2 s t (copyT s t dst)) w
      = mkCfg dst 0 0 (inputCells s w) (fun _ => 0) (initial (mk 2 s t (copyT s t dst)) w) := by
  refine cfg_ext rfl ?_ ?_ rfl
  · funext k; simp only [mkCfg, initial]; by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · funext k j
    simp only [mkCfg]
    by_cases h0 : k = 0
    · subst h0
      simp only [if_true, if_pos rfl, eq_self_iff_true]
      exact inputCells_eq (mk 2 s t (copyT s t dst)) w j
    · by_cases hk : k = dst
      · rw [hk]
        simp only [if_neg (Ne.symm hd), if_true, initial]
        rw [if_neg hd, if_neg (show ¬ (dst = 0 ∧ (0:ℤ) ≤ j) from fun h => hd h.1)]
      · simp [h0, hk]

/-- From a fresh start the copier reaches its halting configuration. -/
theorem copy_from_initial (hd : dst ≠ 0) (w : Word) :
    ∃ c, iterCfg (2*w.length + 2) (initial (mk 2 s t (copyT s t dst)) w) = some c ∧ halted c ∧
      c.revOutput = [] ∧ c.head = (fun _ => 0) ∧
      (∀ j, c.cells 0 j = inputCells s w j) ∧ (∀ j, c.cells dst j = inputCells s w j) ∧
      (∀ k, k ≠ 0 → k ≠ dst → ∀ j, c.cells k j = (initial (mk 2 s t (copyT s t dst)) w).cells k j) := by
  refine ⟨_, by rw [initial_eq hd w]; exact copy_run hd w _, halted_two _ _ _ _, rfl, ?_, ?_, ?_, ?_⟩
  · funext k; simp only [mkCfg, initial]; by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · intro j; simp [mkCfg]
  · intro j; simp [mkCfg, Ne.symm hd]
  · intro k h0 hk j; simp [mkCfg, h0, hk]

end AtlasTMCopy

/-! ===== Solutions.Atlas_tm_gate ===== -/

/-! # Truncating a machine's output

`gateT T g` runs `T` but prints only while tape `g` holds a nonblank cell under
its head, advancing that head once per printed bit. Starting with `m` nonblank
cells, the gated machine prints exactly the first `m` bits of `T`'s output. -/

namespace AtlasTMGate
open Atlas500.B AtlasTMSeq

variable {q s t : ℕ}

def gateT (T : Tbl q s t) (g : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w m o =>
        match o with
        | none => .step n w m none
        | some b =>
            if reads g = 0 then .step n w m none
            else .step n w (fun k => if k = g then .right else m k) (some b)

/-- `m` nonblank cells at positions `0, …, m-1`. -/
def counter (s : ℕ) (m : ℕ) : ℤ → Fin (s+3) := fun j => if 0 ≤ j ∧ j < m then 1 else 0

theorem counter_lt {m : ℕ} {j : ℕ} (h : j < m) : counter s m (j : ℤ) ≠ 0 := by
  have hc : (0:ℤ) ≤ (j:ℤ) ∧ (j:ℤ) < (m:ℤ) := ⟨by positivity, by exact_mod_cast h⟩
  simp only [counter, if_pos hc]
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]

theorem counter_ge {m : ℕ} {j : ℕ} (h : m ≤ j) : counter s m (j : ℤ) = 0 := by
  simp only [counter]
  rw [if_neg (by push_cast; omega)]

/-- The first `m` bits printed so far, kept in reverse like `revOutput`. -/
def gated (L : Word) (m : ℕ) : Word := ((L.reverse).take m).reverse

theorem gated_length (L : Word) (m : ℕ) : (gated L m).length = min L.length m := by
  simp [gated, Nat.min_comm]

theorem gated_cons_lt {L : Word} {m : ℕ} (h : L.length < m) (b : Bool) :
    gated (b :: L) m = b :: gated L m := by
  have h1 : (b :: L).reverse = L.reverse ++ [b] := by simp
  have h2 : (L.reverse ++ [b]).length ≤ m := by simp; omega
  simp only [gated, h1, List.take_of_length_le h2, List.reverse_append, List.reverse_reverse,
    List.take_of_length_le (show L.reverse.length ≤ m by simp; omega)]
  simp

theorem gated_cons_ge {L : Word} {m : ℕ} (h : m ≤ L.length) (b : Bool) :
    gated (b :: L) m = gated L m := by
  have h1 : (b :: L).reverse = L.reverse ++ [b] := by simp
  simp only [gated, h1]
  rw [List.take_append_of_le_length (by simpa using h)]

/-- A literal counter is a gauge for `m`. -/
theorem counter_gauge {m : ℕ} (j : ℤ) : (counter s m j = 0 ↔ ¬ (0 ≤ j ∧ j < m)) := by
  simp only [counter]
  by_cases hj : 0 ≤ j ∧ j < (m : ℤ)
  · rw [if_pos hj]
    simp only [hj, not_true, iff_false]
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]
  · rw [if_neg hj]; simp [hj]

/-- A copy of the input is a gauge for `|w|`. -/
theorem inputCells_gauge (w : Word) (j : ℤ) :
    (inputCells s w j = 0 ↔ ¬ (0 ≤ j ∧ j < w.length)) := by
  constructor
  · intro hz hj
    exact inputCells_ne s w j hj.1 hj.2 hz
  · intro hj
    exact inputCells_blank s w j (by by_contra hc; exact hj ⟨by omega, by omega⟩)

/-! ## The gated machine, over a machine placed on a block of tapes

`gateT (remapT σ τ T₀) g` is the machine `T₀`, placed by `σ`, printing only its
first `m` bits. Because `remapT` writes back what it reads on every tape outside
the image of `σ`, the counter tape is never disturbed. -/

variable {t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {g : Fin (t+1)}

structure GateRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (g : Fin (t+1)) (m : ℕ) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (gateT (remapT σ τ T₀) g))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headg : C.head g = (min c.revOutput.length m : ℕ)
  cellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))
  out : C.revOutput = gated c.revOutput m

theorem rd_gate (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

/-- The gated machine's action, in terms of `T₀`'s. -/
theorem table_gate (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    gateT (remapT σ τ T₀) g C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some b =>
              if rd C g = 0 then
                .step n (fun k => match τ k with | some a => w a | none => rd C k)
                        (fun k => match τ k with | some a => mv a | none => .stay) none
              else
                .step n (fun k => match τ k with | some a => w a | none => rd C k)
                        (fun k => if k = g then .right
                                  else match τ k with | some a => mv a | none => .stay) (some b) := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_gate hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [gateT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)


theorem step_gate_none (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_gate hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

/-- The counter cell under the head is nonblank exactly while bits remain. -/
theorem rd_counter {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    (rd C g = 0 ↔ m ≤ c.revOutput.length) := by
  rw [show rd C g = C.cells g (C.head g) from rfl, h.headg, h.cellsg]
  constructor
  · intro hz
    by_contra hlt
    exact hz ⟨by positivity, by push_cast; omega⟩
  · intro hge h1
    have := h1.2
    push_cast at this
    omega

theorem step_gate_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {m : ℕ}
    {c d : Config (mk q s t₂ T₀)} {C : Config (mk q s t (gateT (remapT σ τ T₀) g))}
    (h : GateRel σ τ g m T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ GateRel σ τ g m T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'g : w' g = rd C g := by simp only [hw', hg]
  have hmv'g : mv' g = Move.stay := by simp only [hmv', hg]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  -- the cells of a step that writes back what it reads are unchanged
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_gate hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'g]; exact h.headg
    · intro j
      show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
      rw [keep g j hw'g]; exact h.cellsg j
    · intro k hk hkg
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    by_cases hlt : c.revOutput.length < m
    · have hne : ¬ (rd C g = 0) := fun hz => absurd ((rd_counter h).mp hz) (by omega)
      refine ⟨{ q := n
                head := fun k => match (if k = g then Move.right else mv' k) with
                  | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
                cells := fun k j => if j = C.head k then w' k else C.cells k j
                revOutput := b :: C.revOutput }, ?_, ?_, ?_⟩
      · simp only [stepCfg]; rw [table_gate hτ h, hT]; simp only [if_neg hne]; rfl
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have hig : σ i ≠ g := fun hc => by
          have h1 : τ g = some i := by rw [← hc]; exact hτ i
          rw [hg] at h1; simp at h1
        dsimp only
        simp only [if_neg hig, hmv'σ i, h.head i]
        all_goals (cases mv i <;> rfl)
      · intro i j
        have hig : σ i ≠ g := fun hc => by
          have h1 : τ g = some i := by rw [← hc]; exact hτ i
          rw [hg] at h1; simp at h1
        dsimp only
        simp only [if_neg hig, hmv'σ i, hw'σ i, h.head i, h.cells i]
        all_goals (by_cases hj : j = c.head i <;> simp [hj])
      · dsimp only
        simp only [h.headg, if_true, hdo]
        have hm : min (b :: c.revOutput).length m = min c.revOutput.length m + 1 := by
          simp only [List.length_cons]; omega
        rw [hm]
        push_cast
        ring
      · intro j
        show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
        rw [keep g j hw'g]; exact h.cellsg j
      · dsimp only; simp only [h.out, hdo]; exact (gated_cons_lt hlt b).symm
      · intro k hk hkg
        exact ⟨by dsimp only; rw [if_neg hkg, hmv'keep k hk],
          fun j => keep k j (hw'keep k hk)⟩
    · have hz : rd C g = 0 := (rd_counter h).mpr (by omega)
      refine ⟨{ q := n
                head := fun k => match mv' k with
                  | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
                cells := fun k j => if j = C.head k then w' k else C.cells k j
                revOutput := C.revOutput }, ?_, ?_, ?_⟩
      · simp only [stepCfg]; rw [table_gate hτ h, hT]; simp only [if_pos hz]; rfl
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
      · intro i j
        dsimp only
        simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
        all_goals (by_cases hj : j = c.head i <;> simp [hj])
      · dsimp only; simp only [hmv'g, h.headg, hdo]
        congr 1
        simp only [List.length_cons]
        omega
      · intro j
        show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
        rw [keep g j hw'g]; exact h.cellsg j
      · dsimp only; simp only [h.out, hdo]; exact (gated_cons_ge (by omega) b).symm
      · intro k hk hkg
        exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩

/-- Tapes outside the machine's block and outside the counter are untouched. -/
def GateFrozen (σ : Fin (t₂+1) → Fin (t+1)) (g : Fin (t+1)) {T : Tbl q s t}
    (C D : Config (mk q s t T)) : Prop :=
  ∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j

theorem iter_gate (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {m : ℕ} :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (gateT (remapT σ τ T₀) g))),
      GateRel σ τ g m T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ GateRel σ τ g m T₀ d D ∧ GateFrozen σ g C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_gate_some hτ hτ' hg h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkg => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkg
        obtain ⟨h3, h4⟩ := hfr' k hk hkg
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem gate_of_fresh {m : ℕ} (w : Word)
    (C : Config (mk q s t (gateT (remapT σ τ T₀) g)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    GateRel σ τ g m T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, hcellsg, ?_⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadg]; rfl
  · rw [hout]; simp [gated, initial]

/-- An `FP` machine placed on a block of tapes, printing only its first `m` bits. -/
theorem gated_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {g : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hg : τ g = none)
    (m : ℕ) (C : Config (mk M.states s t (gateT (remapT σ τ (liftSymT hs M.table)) g)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (gateT (remapT σ τ (liftSymT hs M.table)) g))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧
        D.revOutput.reverse = (fM w).take m ∧ GateFrozen σ g C D ∧
        D.head g = ((min (fM w).length m : ℕ) : ℤ) ∧
        (∀ j, (D.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_gate hτ hτ' hg n _ DL C
    (gate_of_fresh w C hq hout hhead hin hblank hheadg hcellsg) hDL
  have hlen : DL.revOutput = (fM w).reverse := by
    rw [hmL.out, ← hoM, List.reverse_reverse]
  refine ⟨n, D, le_of_lt hlt, hD, ?_, ?_, hfr, ?_, hrel.cellsg⟩
  · exact step_gate_none hτ hrel (step_liftSym_none hmL hhalt)
  · rw [hrel.out, gated, List.reverse_reverse, hlen, List.reverse_reverse]
  · rw [hrel.headg, hlen, List.length_reverse]

end AtlasTMGate

/-! ===== Solutions.Atlas_tm_tally ===== -/

/-! # Measuring an output with a tape

`tallyT T g` runs `T` but prints nothing: each bit `T` would print instead writes
a nonblank cell on tape `g` and advances that head. After the run, tape `g` is a
gauge for the length of `T`'s output — so the *length* of any `FP` function's
output becomes available to a later stage, which `FP` itself cannot read.

`rewindT` then returns the gauge head to `0`. -/

namespace AtlasTMTally
open Atlas500.B AtlasTMSeq AtlasTMGate

variable {q s t t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {g : Fin (t+1)}

/-! ## Output grows by at most one bit per step -/

theorem step_output_le {M : TM} {c d : Config M} (h : stepCfg c = some d) :
    d.revOutput.length ≤ c.revOutput.length + 1 := by
  simp only [stepCfg] at h
  cases hT : M.table c.q (rd c) false with
  | halt => rw [hT] at h; simp at h
  | step n w mv o =>
    rw [hT] at h
    simp only [Option.some.injEq] at h
    subst h
    show (o.toList ++ c.revOutput).length ≤ _
    cases o <;> simp

theorem iter_output_le {M : TM} : ∀ (n : ℕ) (c d : Config M), iterCfg n c = some d →
    d.revOutput.length ≤ c.revOutput.length + n := by
  intro n
  induction n with
  | zero =>
    intro c d h
    simp only [iterCfg, Option.some.injEq] at h
    subst h
    omega
  | succ n ih =>
    intro c d h
    simp only [iterCfg] at h
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some c' =>
      rw [hs, Option.bind_some] at h
      have h1 := ih c' d h
      have h2 := step_output_le hs
      omega

def tallyT (T : Tbl q s t) (g : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w mv o =>
        match o with
        | none => .step n w mv none
        | some _ => .step n (fun k => if k = g then 1 else w k)
                            (fun k => if k = g then .right else mv k) none

structure TallyRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (g : Fin (t+1)) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (tallyT (remapT σ τ T₀) g))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headg : C.head g = (c.revOutput.length : ℤ)
  cellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < c.revOutput.length))
  out : C.revOutput = []

theorem rd_tally (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

theorem table_tally (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C) :
    tallyT (remapT σ τ T₀) g C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some _ =>
              .step n (fun k => if k = g then 1
                                else match τ k with | some a => w a | none => rd C k)
                      (fun k => if k = g then .right
                                else match τ k with | some a => mv a | none => .stay) none := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_tally hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [tallyT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)

theorem step_tally_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_tally hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

theorem step_tally_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {c d : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))}
    (h : TallyRel σ τ g T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ TallyRel σ τ g T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'g : w' g = rd C g := by simp only [hw', hg]
  have hmv'g : mv' g = Move.stay := by simp only [hmv', hg]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hσg : ∀ i, σ i ≠ g := by
    intro i hc
    have h1 : τ g = some i := by rw [← hc]; exact hτ i
    rw [hg] at h1; simp at h1
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  have hone : (1 : Fin (s+3)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_tally hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'g]; exact h.headg
    · intro j
      show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
      rw [keep g j hw'g]; exact h.cellsg j
    · intro k hk hkg
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    refine ⟨{ q := n
              head := fun k => match (if k = g then Move.right else mv' k) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then (if k = g then 1 else w' k)
                                  else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_tally hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i
      dsimp only
      simp only [if_neg (hσg i), hmv'σ i, h.head i]
      all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [if_neg (hσg i), hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only
      simp only [h.headg, if_true, hdo]
      simp only [List.length_cons]
      push_cast
      ring
    · intro j
      show ((if j = C.head g then (if g = g then 1 else w' g) else C.cells g j) = 0 ↔ _)
      rw [if_pos rfl, hdo, h.headg]
      by_cases hj : j = (c.revOutput.length : ℤ)
      · rw [if_pos hj, hj]
        simp only [hone, false_iff, not_not, List.length_cons]
        exact ⟨by positivity, by push_cast; omega⟩
      · rw [if_neg hj, h.cellsg j]
        simp only [List.length_cons]
        constructor
        · intro h1 h2
          refine h1 ⟨h2.1, ?_⟩
          push_cast at h2 ⊢
          rcases lt_or_eq_of_le (show j ≤ (c.revOutput.length : ℤ) by omega) with h3 | h3
          · exact h3
          · exact absurd h3 hj
        · intro h1 h2
          refine h1 ⟨h2.1, ?_⟩
          push_cast at h2 ⊢
          omega
    · intro k hk hkg
      exact ⟨by dsimp only; rw [if_neg hkg, hmv'keep k hk],
        fun j => by
          show (if j = C.head k then (if k = g then 1 else w' k) else C.cells k j) = C.cells k j
          rw [if_neg hkg]
          exact keep k j (hw'keep k hk)⟩

theorem iter_tally (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (tallyT (remapT σ τ T₀) g))),
      TallyRel σ τ g T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ TallyRel σ τ g T₀ d D ∧ GateFrozen σ g C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_tally_some hτ hτ' hg h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkg => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkg
        obtain ⟨h3, h4⟩ := hfr' k hk hkg
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem tally_of_fresh (w : Word) (C : Config (mk q s t (tallyT (remapT σ τ T₀) g)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, C.cells g j = 0) :
    TallyRel σ τ g T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, fun j => ?_, hout⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadg]; simp [initial]
  · rw [hcellsg j]
    simp only [true_iff]
    intro hc
    have h2 := hc.2
    simp only [initial, List.length_nil, Nat.cast_zero] at h2
    omega

/-- An `FP` machine placed on a block of tapes, measuring its output on tape `g`
instead of printing it. -/
theorem tally_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {g : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hg : τ g = none)
    (C : Config (mk M.states s t (tallyT (remapT σ τ (liftSymT hs M.table)) g)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, C.cells g j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (tallyT (remapT σ τ (liftSymT hs M.table)) g))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧ D.revOutput = [] ∧
        D.head g = ((fM w).length : ℤ) ∧
        (∀ j, (D.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < (fM w).length))) ∧ GateFrozen σ g C D ∧
        (fM w).length ≤ n := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_tally hτ hτ' hg n _ DL C
    (tally_of_fresh w C hq hout hhead hin hblank hheadg hcellsg) hDL
  have hlen : DL.revOutput.length = (fM w).length := by
    rw [hmL.out, ← hoM, List.length_reverse]
  have hbound : (fM w).length ≤ n := by
    have := iter_output_le n (initial M w) dM hiter
    rw [← hoM, List.length_reverse]
    simpa [initial] using this
  exact ⟨n, D, le_of_lt hlt, hD, step_tally_none hτ hrel (step_liftSym_none hmL hhalt),
    hrel.out, by rw [hrel.headg, hlen], by rw [← hlen]; exact hrel.cellsg, hfr, hbound⟩

/-! ## Rewinding the gauge head

After a tally the gauge head sits at the right end of the gauge. `rewindT` walks
it back: one step left, then left while the cell is nonblank, then one step right
onto position `0`. -/

def rewindT (s t : ℕ) (g : Fin (t+1)) : Tbl 2 s t := fun i reads _ =>
  match i with
  | 0 => .step 1 reads (fun k => if k = g then .left else .stay) none
  | 1 => if reads g = 0 then .step 2 reads (fun k => if k = g then .right else .stay) none
         else .step 1 reads (fun k => if k = g then .left else .stay) none
  | 2 => .halt

variable {s t : ℕ}

/-- Walking left: from position `q-1`, with the gauge nonblank on `[0, m)` and
`q ≤ m`, state `1` reaches state `2` with the head at `0` in `q+1` steps. -/
theorem rewind_back (g : Fin (t+1)) (m : ℕ) :
    ∀ (p : ℕ), p ≤ m → ∀ (C : Config (mk 2 s t (rewindT s t g))),
      C.q = 1 → C.head g = (p : ℤ) - 1 →
      (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 2 s t (rewindT s t g)), iterCfg (p+1) C = some D ∧ stepCfg D = none ∧
        D.head g = 0 ∧ D.revOutput = C.revOutput ∧
        (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k j, D.cells k j = C.cells k j) := by
  intro p
  induction p with
  | zero =>
    intro _ C hq hhead hgauge
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.1; push_cast at h1; try omega)
    refine ⟨{ q := 2
              head := fun k => if k = g then C.head k + 1 else C.head k
              cells := fun k j => if j = C.head k then rd C k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [iterCfg, stepCfg, hq, rewindT, if_pos hz, Option.bind_some]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    · simp only [stepCfg, rewindT]
      rfl
    · show (if g = g then C.head g + 1 else C.head g) = 0
      rw [if_pos rfl, hhead]
      push_cast
      try ring
    · intro k hk
      show (if k = g then C.head k + 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
  | succ p ih =>
    intro hpm C hq hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      have h1 := (hgauge _).mp hz
      exact h1 ⟨by push_cast; omega, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 1
          head := fun k => if k = g then C.head k - 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, hq]
      simp only [rewindT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hh0, hout, hh, hc⟩ := ih (by omega)
      { q := 1
        head := fun k => if k = g then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } rfl
      (by show (if g = g then C.head g - 1 else C.head g) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [hkeep g j]; exact hgauge j)
    refine ⟨D, ?_, hhalt, hh0, hout, ?_, ?_⟩
    · simp only [iterCfg, hstep, Option.bind_some]; exact hD
    · intro k hk
      rw [hh k hk]
      show (if k = g then C.head k - 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      rw [hc k j]
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      rw [hkeep k j]

/-- The whole rewind: from state `0` with the head at the right end of the gauge,
`p+2` steps put it back on position `0`. -/
theorem rewind_run (g : Fin (t+1)) (m p : ℕ) (hp : p ≤ m) (C : Config (mk 2 s t (rewindT s t g)))
    (hq : C.q = 0) (hhead : C.head g = (p : ℤ))
    (hgauge : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    ∃ D : Config (mk 2 s t (rewindT s t g)), iterCfg (p+2) C = some D ∧ stepCfg D = none ∧
      D.head g = 0 ∧ D.revOutput = C.revOutput ∧
      (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k j, D.cells k j = C.cells k j) := by
  have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
      (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
    intro k j
    by_cases hj : j = C.head k
    · rw [if_pos hj, hj]; rfl
    · rw [if_neg hj]
  have hstep : stepCfg C = some
      { q := 1
        head := fun k => if k = g then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } := by
    simp only [stepCfg, hq, rewindT]
    refine congrArg some (cfg_ext rfl ?_ rfl rfl)
    funext k
    by_cases hk : k = g <;> simp [hk]
  obtain ⟨D, hD, hhalt, hh0, hout, hh, hc⟩ := rewind_back g m p hp
    { q := 1
      head := fun k => if k = g then C.head k - 1 else C.head k
      cells := fun k j => if j = C.head k then rd C k else C.cells k j
      revOutput := C.revOutput } rfl
    (by show (if g = g then C.head g - 1 else C.head g) = _
        rw [if_pos rfl, hhead])
    (fun j => by
      show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
      rw [hkeep g j]; exact hgauge j)
  refine ⟨D, ?_, hhalt, hh0, hout, ?_, ?_⟩
  · have : p + 2 = 1 + (p+1) := by omega
    rw [this]
    refine iterCfg_add 1 (p+1) C _ D ?_ hD
    simp only [iterCfg, hstep, Option.bind_some]
  · intro k hk
    rw [hh k hk]
    show (if k = g then C.head k - 1 else C.head k) = C.head k
    rw [if_neg hk]
  · intro k j
    rw [hc k j]
    show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
    rw [hkeep k j]

end AtlasTMTally

/-! ===== Solutions.Atlas_tm_record ===== -/

/-! # Recording an output on a tape

`recordT T r` runs `T` but prints nothing: each bit `T` would print is written on
tape `r` as the symbol `sym s b`, and that head advances. After the run, tape `r`
holds `T`'s whole output in exactly the format `initial` gives an input — so
another machine can be started on it.

This is what makes `FP` closed under composition. -/

namespace AtlasTMRecord
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally

variable {q s t t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {r : Fin (t+1)}

def recordT (T : Tbl q s t) (r : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w mv o =>
        match o with
        | none => .step n w mv none
        | some b => .step n (fun k => if k = r then sym s b else w k)
                            (fun k => if k = r then .right else mv k) none

/-- One more bit at the end of a word changes one cell of its tape image. -/
theorem inputCells_snoc (L : Word) (b : Bool) (j : ℤ) :
    inputCells s (L ++ [b]) j = if j = (L.length : ℤ) then sym s b else inputCells s L j := by
  by_cases h0 : j ≥ 0
  · simp only [inputCells, if_pos h0]
    by_cases hj : j = (L.length : ℤ)
    · rw [if_pos hj, hj]
      simp only [Int.toNat_natCast]
      rw [List.getElem?_append_right (by omega)]
      simp
    · rw [if_neg hj]
      by_cases hlt : j.toNat < L.length
      · rw [List.getElem?_append_left hlt]
      · have h1 : (L ++ [b])[j.toNat]? = none := by
          refine List.getElem?_eq_none ?_
          simp only [List.length_append, List.length_singleton]
          omega
        have h2 : L[j.toNat]? = none := List.getElem?_eq_none (by omega)
        rw [h1, h2]
  · have hj : j ≠ (L.length : ℤ) := by omega
    simp only [inputCells, if_neg h0, if_neg hj]

structure RecordRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (r : Fin (t+1)) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (recordT (remapT σ τ T₀) r))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headr : C.head r = (c.revOutput.length : ℤ)
  cellsr : ∀ j, C.cells r j = inputCells s c.revOutput.reverse j
  out : C.revOutput = []

theorem rd_record (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

theorem table_record (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C) :
    recordT (remapT σ τ T₀) r C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some b =>
              .step n (fun k => if k = r then sym s b
                                else match τ k with | some a => w a | none => rd C k)
                      (fun k => if k = r then .right
                                else match τ k with | some a => mv a | none => .stay) none := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_record hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [recordT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)

theorem step_record_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_record hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

theorem step_record_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hr : τ r = none) {c d : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))}
    (h : RecordRel σ τ r T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ RecordRel σ τ r T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ r → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'r : w' r = rd C r := by simp only [hw', hr]
  have hmv'r : mv' r = Move.stay := by simp only [hmv', hr]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hσr : ∀ i, σ i ≠ r := by
    intro i hc
    have h1 : τ r = some i := by rw [← hc]; exact hτ i
    rw [hr] at h1; simp at h1
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_record hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'r]; exact h.headr
    · intro j
      show (if j = C.head r then w' r else C.cells r j) = _
      rw [keep r j hw'r]; exact h.cellsr j
    · intro k hk hkr
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    refine ⟨{ q := n
              head := fun k => match (if k = r then Move.right else mv' k) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then (if k = r then sym s b else w' k)
                                  else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_record hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i
      dsimp only
      simp only [if_neg (hσr i), hmv'σ i, h.head i]
      all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [if_neg (hσr i), hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only
      simp only [h.headr, if_true, hdo]
      simp only [List.length_cons]
      push_cast
      ring
    · intro j
      show (if j = C.head r then (if r = r then sym s b else w' r) else C.cells r j) = _
      rw [if_pos rfl, h.headr, hdo]
      have hrev : (b :: c.revOutput).reverse = c.revOutput.reverse ++ [b] := by simp
      rw [hrev, inputCells_snoc, List.length_reverse]
      by_cases hj : j = (c.revOutput.length : ℤ)
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]
        exact h.cellsr j
    · intro k hk hkr
      exact ⟨by dsimp only; rw [if_neg hkr, hmv'keep k hk],
        fun j => by
          show (if j = C.head k then (if k = r then sym s b else w' k) else C.cells k j)
            = C.cells k j
          rw [if_neg hkr]
          exact keep k j (hw'keep k hk)⟩

theorem iter_record (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hr : τ r = none) :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (recordT (remapT σ τ T₀) r))),
      RecordRel σ τ r T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ RecordRel σ τ r T₀ d D ∧ GateFrozen σ r C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_record_some hτ hτ' hr h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkr => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkr
        obtain ⟨h3, h4⟩ := hfr' k hk hkr
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem record_of_fresh (w : Word) (C : Config (mk q s t (recordT (remapT σ τ T₀) r)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadr : C.head r = 0) (hcellsr : ∀ j, C.cells r j = 0) :
    RecordRel σ τ r T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, fun j => ?_, hout⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadr]; simp [initial]
  · rw [hcellsr j]
    simp only [initial, List.reverse_nil, inputCells]
    by_cases h0 : j ≥ 0
    · rw [if_pos h0]
      simp
    · rw [if_neg h0]

/-- An `FP` machine placed on a block of tapes, writing its output on tape `r` in
the format a machine's input tape has. -/
theorem record_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {r : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hr : τ r = none)
    (C : Config (mk M.states s t (recordT (remapT σ τ (liftSymT hs M.table)) r)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadr : C.head r = 0) (hcellsr : ∀ j, C.cells r j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (recordT (remapT σ τ (liftSymT hs M.table)) r))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧ D.revOutput = [] ∧
        D.head r = ((fM w).length : ℤ) ∧ (∀ j, D.cells r j = inputCells s (fM w) j) ∧
        GateFrozen σ r C D ∧ (fM w).length ≤ n := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_record hτ hτ' hr n _ DL C
    (record_of_fresh w C hq hout hhead hin hblank hheadr hcellsr) hDL
  have hrev : DL.revOutput.reverse = fM w := by rw [hmL.out, hoM]
  have hbound : (fM w).length ≤ n := by
    have h1 := iter_output_le n (initial M w) dM hiter
    rw [← hoM, List.length_reverse]
    simpa [initial] using h1
  refine ⟨n, D, le_of_lt hlt, hD, step_record_none hτ hrel (step_liftSym_none hmL hhalt),
    hrel.out, ?_, fun j => ?_, hfr, hbound⟩
  · rw [hrel.headr, ← hrev, List.length_reverse]
  · rw [hrel.cellsr j, hrev]

end AtlasTMRecord

/-! ===== Solutions.Atlas_tm_emit ===== -/

/-! # Printing without reading: constants, and one bit per gauge cell -/

namespace AtlasTMEmit
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally

variable {s t : ℕ}

/-! ## A constant word -/

def constT (v : Word) (s t : ℕ) : Tbl v.length s t := fun i reads _ =>
  if h : i.val < v.length then .step ⟨i.val+1, by omega⟩ reads (fun _ => .stay) (some v[i.val])
  else .halt

theorem const_loop (v : Word) :
    ∀ (d p : ℕ), p + d = v.length → ∀ (C : Config (mk v.length s t (constT v s t))),
      C.q.val = p → C.revOutput = (v.take p).reverse →
      ∃ D : Config (mk v.length s t (constT v s t)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = v.reverse := by
  intro d
  induction d with
  | zero =>
    intro p hp C hq hout
    refine ⟨C, rfl, ?_, ?_⟩
    · simp only [stepCfg, constT]
      rw [dif_neg (show ¬ C.q.val < v.length by omega)]
    · rw [hout, show p = v.length by omega, List.take_length]
  | succ d ih =>
    intro p hp C hq hout
    have hlt : C.q.val < v.length := by omega
    have hstep : stepCfg C = some
        { q := ⟨C.q.val+1, by show C.q.val + 1 < v.length + 1; omega⟩
          head := C.head
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := v[C.q.val] :: C.revOutput } := by
      simp only [stepCfg, constT]
      rw [dif_pos hlt]
      refine congrArg some (cfg_ext rfl rfl rfl rfl)
    obtain ⟨D, hD, hhalt, hvout⟩ := ih (p+1) (by omega)
      { q := ⟨C.q.val+1, by show C.q.val + 1 < v.length + 1; omega⟩
        head := C.head
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := v[C.q.val] :: C.revOutput } (by show C.q.val + 1 = p + 1; rw [hq])
      (by
        show v[C.q.val] :: C.revOutput = (v.take (p+1)).reverse
        rw [hout, List.take_add_one, List.reverse_append]
        simp only [List.getElem?_eq_getElem (show p < v.length by omega)]
        simp [hq])
    exact ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, hvout⟩

theorem fp_const (v : Word) : FP (fun _ => v) := by
  refine ⟨mk v.length 0 0 (constT v 0 0), v.length + 1, 0, fun w => ?_⟩
  obtain ⟨D, hD, hhalt, hout⟩ := const_loop (s := 0) (t := 0) v v.length 0 (by omega)
    (initial (mk v.length 0 0 (constT v 0 0)) w) (by simp [initial]) (by simp [initial])
  have hsim := sim_of_iter (mk v.length 0 0 (constT v 0 0)) v.length _ D hD 1 _ (sim_halt hhalt 0)
  rw [hout, List.reverse_reverse] at hsim
  have hfuel : v.length + 1 ≤ polyBound (v.length+1) 0 w.length := by
    simp [polyBound]
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hsim extra

/-! ## One bit per remaining gauge cell -/

def emitT (s t : ℕ) (g : Fin (t+1)) (b : Bool) : Tbl 0 s t := fun _ reads _ =>
  if reads g = 0 then .halt
  else .step 0 reads (fun k => if k = g then .right else .stay) (some b)

theorem emit_loop (g : Fin (t+1)) (b : Bool) (m : ℕ) :
    ∀ (n p : ℕ), p + n = m → ∀ (C : Config (mk 0 s t (emitT s t g b))),
      C.head g = (p : ℤ) → (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 0 s t (emitT s t g b)), iterCfg n C = some D ∧ stepCfg D = none ∧
        D.revOutput = List.replicate n b ++ C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro p hp C hhead hgauge
    refine ⟨C, rfl, ?_, by simp⟩
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.2; push_cast at h1; omega)
    simp only [stepCfg, emitT, if_pos hz]
  | succ n ih =>
    intro p hp C hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      exact (hgauge (p : ℤ)).mp hz ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = g then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := b :: C.revOutput } := by
      simp only [stepCfg, emitT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = g then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := b :: C.revOutput }
      (by show (if g = g then C.head g + 1 else C.head g) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [hkeep g j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    show List.replicate n b ++ ((Option.some b).toList ++ C.revOutput)
      = List.replicate (n+1) b ++ _
    rw [show (Option.some b).toList = [b] from rfl, ← List.append_assoc,
      ← List.replicate_succ']

end AtlasTMEmit

/-! ===== Solutions.Atlas_fp_concat ===== -/

/-! # `FP` is closed under concatenation of outputs

Given machines for `f` and `g`, one machine prints `f w` and then `g w`: it first
copies its input to a spare tape, runs the first machine on tape `0`, and then
runs the second machine on the spare copy. -/

namespace AtlasFPConcat
open Atlas500.B AtlasTMSeq AtlasTMCopy

theorem fp_concat (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => f w ++ g w) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mg, Bg, kg, hgr⟩ := hg
  set s := max Mf.symbols Mg.symbols with hs
  set tf := Mf.tapes with htf
  set tg := Mg.tapes with htg
  set t := tf + tg + 2 with ht
  set spare : Fin (t+1) := ⟨tf+1, by omega⟩ with hspare
  have hspare0 : spare ≠ 0 := by
    simp only [hspare, Ne, Fin.ext_iff]
    simp
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if h : k.val < tf+1 then some ⟨k.val, h⟩ else none with hτfdef
  set σg : Fin (tg+1) → Fin (t+1) := fun i => ⟨tf+1+i.val, by omega⟩ with hσg
  set τg : Fin (t+1) → Option (Fin (tg+1)) :=
    fun k => if h : tf+1 ≤ k.val ∧ k.val - (tf+1) < tg+1 then some ⟨k.val - (tf+1), h.2⟩ else none
    with hτgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτg : ∀ i, τg (σg i) = some i := by
    intro i
    have h : tf+1 ≤ (σg i).val ∧ (σg i).val - (tf+1) < tg+1 := by
      simp only [hσg]; exact ⟨by omega, by simp; omega⟩
    simp only [hτgdef, dif_pos h]
    simp [hσg, Fin.ext_iff]
  have hτg' : ∀ k a, τg k = some a → σg a = k := by
    intro k a hk
    simp only [hτgdef] at hk
    split at hk
    · rename_i h
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσg, Fin.ext_iff]
      omega
    · simp at hk
  -- the three stages
  set Tf : Tbl Mf.states s t := remapT σf τf (liftSymT (le_max_left Mf.symbols Mg.symbols) Mf.table)
    with hTf
  set Tg : Tbl Mg.states s t := remapT σg τg (liftSymT (le_max_right Mf.symbols Mg.symbols) Mg.table)
    with hTg
  set I : Tbl (2+1+Mf.states) s t := seqT (copyT s t spare) Tf with hI
  refine ⟨mk (2+1+Mf.states+1+Mg.states) s t (seqT I Tg), Bf + Bg + 7, max kf kg + 1, fun w => ?_⟩
  -- stage 0: copy the input
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hspare0 w
  -- the composite starts where the copier starts
  have hinit₁ : (initial (mk (2+1+Mf.states) s t I) w)
      = lift₁ (T₂ := Tf) (initial (mk 2 s t (copyT s t spare)) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hinit₂ : (initial (mk (2+1+Mf.states+1+Mg.states) s t (seqT I Tg)) w)
      = lift₁ (T₂ := Tg) (initial (mk (2+1+Mf.states) s t I) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  -- stage 1: run the machine for `f` on tape 0
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσgspare : σg 0 = spare := by apply Fin.val_injective; simp [hσg, hspare]
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hfrf⟩ :=
    foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mg.symbols) hτf hτf'
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by
        show c₀.head (σf i) = 0
        rw [hhead₀])
      (fun j => by
        show c₀.cells (σf 0) j = inputCells s w j
        rw [hσf0]
        exact hcell0 j)
      (fun i hi j => by
        have h1 : σf i ≠ 0 := by
          intro hc
          refine hi (Fin.val_injective ?_)
          have hv := congrArg Fin.val hc
          simpa [hσf] using hv
        have h2 : σf i ≠ spare := by
          simp only [hσf, hspare, Ne, Fin.ext_iff]
          have := i.isLt
          omega
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) h1 h2 j, initial_cells_zero _ w h1 j])
  -- tapes beyond the first machine's block are untouched
  have hfrozen : ∀ (kk : Fin (t+1)), tf+1 ≤ kk.val →
      Df.head kk = c₀.head kk ∧ ∀ j, (Df.cells kk j).val = (c₀.cells kk j).val := by
    intro kk hk
    refine hfrf kk (fun i hc => ?_)
    have hv := congrArg Fin.val hc
    simp only [hσf] at hv
    have := i.isLt
    omega
  have hσgval : ∀ i : Fin (tg+1), tf+1 ≤ (σg i).val := by
    intro i; simp only [hσg]; omega
  have hσg0 : ∀ i : Fin (tg+1), σg i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσg] at hv
    simp at hv
  have hσgsp : ∀ i : Fin (tg+1), i ≠ 0 → σg i ≠ spare := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσg, hspare] at hv
    simp only [Fin.val_zero]
    omega
  -- stage 2: run the machine for `g` on the spare copy
  obtain ⟨ng, Dg, hng, hDg, hhaltg, houtg, -⟩ :=
    foreign_run (M := Mg) (fM := g) hgr (le_max_right Mf.symbols Mg.symbols) hτg hτg'
      ⟨0, Df.head, Df.cells, []⟩ w rfl rfl
      (fun i => by
        show Df.head (σg i) = 0
        rw [(hfrozen (σg i) (hσgval i)).1, hhead₀])
      (fun j => by
        show Df.cells (σg 0) j = inputCells s w j
        refine Fin.val_injective ?_
        rw [(hfrozen (σg 0) (hσgval 0)).2 j, hσgspare, hcellsp j])
      (fun i hi j => by
        show Df.cells (σg i) j = 0
        refine Fin.val_injective ?_
        rw [(hfrozen (σg i) (hσgval i)).2 j, hother (σg i) (hσg0 i) (hσgsp i hi) j,
          initial_cells_zero _ w (hσg0 i) j])
  have hsimg : sim (mk Mg.states s t Tg) (ng+1) zeros
      (⟨0, Df.head, Df.cells, []⟩ : Config (mk Mg.states s t Tg)) = some (g w) := by
    rw [← houtg]
    exact sim_of_iter _ ng _ _ hDg 1 _ (sim_halt hhaltg 0)
  -- the first two stages, as a run of the inner composite
  have hI_run : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I) w)
      = some (lift₂ (T₁ := copyT s t spare) Df) := by
    rw [hinit₁]
    have h1 := iter_lift₁ (T₂ := Tf) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Tf) c₀)
        = some (lift₂ (T₁ := copyT s t spare)
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Tf))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t spare) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  -- all three stages
  have hfinal := seq_run (T₁ := I) (T₂ := Tg) (initial (mk (2+1+Mf.states) s t I) w)
      (2*w.length+2+1+nf) (lift₂ Df) hI_run (halted_lift₂ hhaltf) (ng+1) (g w) hsimg
  rw [← hinit₂] at hfinal
  have hout : (lift₂ (T₁ := copyT s t spare) Df).revOutput.reverse = f w := houtf
  rw [hout] at hfinal
  -- pad the clock
  have hfuel : 2*w.length+2+1+nf+1+(ng+1)
      ≤ polyBound (Bf + Bg + 7) (max kf kg + 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (w.length+1)^kg ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    have hng' : ng ≤ Bg * (w.length+1)^kg := hng
    simp only [polyBound]
    calc 2*w.length+2+1+nf+1+(ng+1) ≤ 7*(w.length+1) + nf + ng := by omega
      _ ≤ 7*(w.length+1)^(max kf kg + 1) + Bf*(w.length+1)^kf + Bg*(w.length+1)^kg := by
          have := Nat.mul_le_mul_left 7 h3
          omega
      _ ≤ 7*(w.length+1)^(max kf kg + 1) + Bf*(w.length+1)^(max kf kg + 1)
            + Bg*(w.length+1)^(max kf kg + 1) := by
          have := Nat.mul_le_mul_left Bf h1
          have := Nat.mul_le_mul_left Bg h2
          omega
      _ = (Bf + Bg + 7) * (w.length+1)^(max kf kg + 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPConcat

/-! ===== Solutions.Atlas_fp_pack ===== -/

/-! # Building structured inputs

A reduction has to hand the next machine a *tuple*, and `tuple` needs each
field's length in unary — a quantity the model cannot read off an output stream.
`fp_unary_len` supplies it by tallying the output on a gauge tape and then
printing one `true` per gauge cell; `fp_frame` and `fp_tuple2` follow. -/

namespace AtlasFPPack
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally AtlasTMEmit AtlasFPConcat

theorem fp_unary_len (f : Word → Word) (hf : FP f) : FP (fun w => unary (f w).length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  set s := Mf.symbols with hs
  set tf := Mf.tapes with htf
  set t := tf + 1 with ht
  set g : Fin (t+1) := ⟨tf+1, by omega⟩ with hgdef
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hgf : τf g = none := by
    simp only [hτfdef, hgdef]
    rw [dif_neg (by simp)]
  have hg0 : g ≠ 0 := by
    simp only [hgdef, Ne, Fin.ext_iff]
    simp
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  set Th : Tbl Mf.states s t :=
    tallyT (remapT σf τf (liftSymT (le_refl Mf.symbols) Mf.table)) g with hTh
  set I1 : Tbl (Mf.states+1+2) s t := seqT Th (rewindT s t g) with hI1
  refine ⟨mk (Mf.states+1+2+1+0) s t (seqT I1 (emitT s t g true)), 3*Bf + 5, max kf 1,
    fun w => ?_⟩
  -- stage 1: measure the output of `f` on the gauge tape
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hgaugef, -, hlenf⟩ :=
    tally_foreign_run (M := Mf) (fM := f) hfr (le_refl Mf.symbols) hτf hτf' hgf
      (initial (mk Mf.states s t Th) w) w rfl rfl
      (fun i => by simp [initial])
      (fun j => by rw [hσf0]; exact inputCells_eq (mk Mf.states s t Th) w j)
      (fun i hi j => initial_cells_zero _ w (hσfne0 i hi) j)
      (by simp [initial])
      (fun j => initial_cells_zero _ w hg0 j)
  -- stage 2: rewind the gauge head
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, -, hcellsr⟩ :=
    rewind_run (s := s) g (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head g = _; rw [hheadf]) hgaugef
  -- stage 3: one `true` per gauge cell
  obtain ⟨De, hDe, hhalte, houte⟩ :=
    emit_loop (s := s) g true (f w).length (f w).length 0 (by omega)
      ⟨0, Dr.head, Dr.cells, []⟩ (by show Dr.head g = _; rw [hheadr]; rfl)
      (fun j => by
        show (Dr.cells g j = 0 ↔ _)
        rw [hcellsr g j]
        exact hgaugef j)
  have hsime : sim (mk 0 s t (emitT s t g true)) ((f w).length+1) zeros
      (⟨0, Dr.head, Dr.cells, []⟩ : Config (mk 0 s t (emitT s t g true)))
      = some (unary (f w).length) := by
    have hh := sim_of_iter (mk 0 s t (emitT s t g true)) (f w).length _ De hDe 1 _
      (sim_halt hhalte 0)
    rw [houte] at hh
    simpa [unary] using hh
  -- chaining
  have hinit1 : (initial (mk (Mf.states+1+2) s t I1) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk Mf.states s t Th) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (nf+1+((f w).length+2)) (initial (mk (Mf.states+1+2) s t I1) w)
      = some (lift₂ (T₁ := Th) Dr) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) nf _ Df hDf
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) Df)
        = some (lift₂ (T₁ := Th) (⟨0, Df.head, Df.cells, []⟩ : Config (mk 2 s t (rewindT s t g))))
        := by
      simp only [iterCfg, step_lift₁, show stepCfg Df = none from hhaltf, Option.bind_some]
      rw [houtf]
    have h3 := iter_lift₂ (T₁ := Th) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (Mf.states+1+2+1+0) s t (seqT I1 (emitT s t g true))) w)
      = lift₁ (T₂ := emitT s t g true) (initial (mk (Mf.states+1+2) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I1) (T₂ := emitT s t g true)
      (initial (mk (Mf.states+1+2) s t I1) w) (nf+1+((f w).length+2)) (lift₂ Dr) hrun1
      (halted_lift₂ hhaltr) ((f w).length+1) (unary (f w).length) hsime
  rw [← hinit2] at hfinal
  rw [show (lift₂ (T₁ := Th) Dr).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := Th) Dr).revOutput = [] from houtr]; rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : nf+1+((f w).length+2)+1+((f w).length+1)
      ≤ polyBound (3*Bf + 5) (max kf 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf 1) := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    simp only [polyBound]
    calc nf+1+((f w).length+2)+1+((f w).length+1) ≤ 3*nf + 5*(w.length+1) := by omega
      _ ≤ 3*(Bf*(w.length+1)^(max kf 1)) + 5*(w.length+1)^(max kf 1) := by
          have e1 := Nat.mul_le_mul_left Bf h1
          have e2 := Nat.mul_le_mul_left 5 h3
          omega
      _ = (3*Bf + 5) * (w.length+1)^(max kf 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

theorem fp_frame (f : Word → Word) (hf : FP f) : FP (fun w => frame (f w)) := by
  have h := fp_concat (fun w => unary (f w).length ++ [false]) f
    (fp_concat (fun w => unary (f w).length) (fun _ => [false]) (fp_unary_len f hf)
      (fp_const [false])) hf
  simpa only [frame, unary] using h

theorem fp_tuple2 (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => tuple [f w, g w]) := by
  have h := fp_concat (fun w => frame (f w)) (fun w => frame (g w)) (fp_frame f hf)
    (fp_frame g hg)
  simpa only [tuple, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

end AtlasFPPack

open Atlas500.B in
theorem solution (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => tuple [f w, g w]) :=
  AtlasFPPack.fp_tuple2 f g hf hg
