-- Prove2me | solution 1 for CountingLinExt33.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T06:23:19.221221+00:00
-- url     : https://prove2.me/submissions/bfaebb52-074d-4797-bbc3-4590434294dd

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

set_option autoImplicit false

namespace CountingLinExt33.Lemma6Proof

open CountingLinExt33 CountingLinExt33.Main MinrankTW

/-! ## Layer A: General polynomial-steps to logarithmic time & space (`RunsWithin`) -/

private theorem logLen_pos (v : ℕ) : 1 ≤ logLen v := by
  unfold logLen; omega

private theorem logLen_zero : logLen 0 = 1 := by
  simp [logLen]

private theorem logLen_mono {a b : ℕ} (h : a ≤ b) : logLen a ≤ logLen b := by
  unfold logLen
  have hs : a.size ≤ b.size :=
    Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp le_rfl))
  omega

private theorem logLen_le_succ (v : ℕ) : logLen v ≤ v + 1 := by
  unfold logLen
  have hs : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem logLen_add_le (a b : ℕ) : logLen (a + b) ≤ max (logLen a) (logLen b) + 1 := by
  unfold logLen
  set s := max a.size b.size
  have ha : a < 2 ^ s :=
    lt_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ s :=
    lt_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hab : a + b < 2 ^ (s + 1) := by
    rw [Nat.pow_succ]; omega
  have hsz : (a + b).size ≤ s + 1 := Nat.size_le.mpr hab
  have hmax : s + 1 = max (a.size + 1) (b.size + 1) := by
    dsimp [s]; omega
  omega

private def instrConstBound : Instr → ℕ
  | .const i v => max i v
  | .add i j k => max i (max j k)
  | .sub i j k => max i (max j k)
  | .half i j => max i j
  | .load i j => max i j
  | .store i j => max i j
  | .jz i l => max i l
  | .halt => 0

private def progConstBound (P : List Instr) : ℕ :=
  P.foldl (fun acc ins => max acc (instrConstBound ins)) 0

private theorem instrConstBound_le_progConstBound (P : List Instr) (pc : ℕ) (ins : Instr)
    (h : P[pc]? = some ins) : instrConstBound ins ≤ progConstBound P := by
  have hmem : ins ∈ P := List.mem_of_getElem? h
  suffices ∀ (l : List Instr) (init : ℕ), ins ∈ l →
      instrConstBound ins ≤ l.foldl (fun acc x => max acc (instrConstBound x)) init by
    exact this P 0 hmem
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro init hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · have hle : ∀ (xs : List Instr) (a : ℕ),
          a ≤ xs.foldl (fun acc x => max acc (instrConstBound x)) a := by
        intro xs
        induction xs with
        | nil => intro a; exact le_rfl
        | cons x xs ihx =>
          intro a; simp only [List.foldl_cons]
          exact le_trans (le_max_left _ _) (ihx _)
      exact le_trans (le_max_right _ _) (hle tl _)
    · exact ih _ htl

private def memLogBound (m : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i, m i ≠ 0 → logLen i ≤ L ∧ logLen (m i) ≤ L

private theorem memLogBound_val {m : ℕ → ℕ} {L : ℕ} (h : memLogBound m L) (hL : 1 ≤ L) (i : ℕ) :
    logLen (m i) ≤ L := by
  by_cases hi : m i = 0
  · rw [hi, logLen_zero]; exact hL
  · exact (h i hi).2

private theorem memLogBound_mono {m : ℕ → ℕ} {L₁ L₂ : ℕ} (h : memLogBound m L₁) (hle : L₁ ≤ L₂) :
    memLogBound m L₂ := fun i hi =>
  ⟨le_trans (h i hi).1 hle, le_trans (h i hi).2 hle⟩

private theorem memLogBound_update {m : ℕ → ℕ} {L a v : ℕ} (hm : memLogBound m L)
    (ha : logLen a ≤ L) (hv : logLen v ≤ L) :
    memLogBound (Function.update m a v) L := by
  intro i hi
  by_cases hia : i = a
  · subst hia
    rw [Function.update_self]
    exact ⟨ha, hv⟩
  · rw [Function.update_of_ne hia] at hi ⊢
    exact hm i hi

private theorem step_memLogBound_and_cost (P : List Instr) (c : Config) (L : ℕ)
    (hm : memLogBound c.mem L) (hP : logLen (progConstBound P) ≤ L) (hL : 1 ≤ L) :
    memLogBound (step P c).mem (L + 1) ∧ stepCost P c ≤ 1 + 7 * (L + 1) := by
  have hm1 : memLogBound c.mem (L + 1) := memLogBound_mono hm (Nat.le_succ L)
  have hval : ∀ x, logLen (c.mem x) ≤ L := memLogBound_val hm hL
  cases hpc : P[c.pc]? with
  | none =>
    simp only [step, stepCost, hpc]
    exact ⟨hm1, by omega⟩
  | some ins =>
    have hb : instrConstBound ins ≤ progConstBound P := instrConstBound_le_progConstBound P c.pc ins hpc
    have hlogb : logLen (instrConstBound ins) ≤ L := le_trans (logLen_mono hb) hP
    cases ins with
    | halt =>
      simp only [step, stepCost, hpc]
      exact ⟨hm1, by omega⟩
    | const i v =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left i v)) hlogb
      have hv : logLen v ≤ L := le_trans (logLen_mono (le_max_right i v)) hlogb
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | add i j k =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hlogb
      have hk : logLen k ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hlogb
      have hmj := hval j
      have hmk := hval k
      have hsum : logLen (c.mem j + c.mem k) ≤ L + 1 :=
        le_trans (logLen_add_le _ _) (by omega)
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) hsum, by omega⟩
    | sub i j k =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hlogb
      have hk : logLen k ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hlogb
      have hmj := hval j
      have hmk := hval k
      have hsub : logLen (c.mem j - c.mem k) ≤ L := le_trans (logLen_mono (Nat.sub_le _ _)) hmj
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | half i j =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmj := hval j
      have hhf : logLen (c.mem j / 2) ≤ L := le_trans (logLen_mono (Nat.div_le_self _ _)) hmj
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | load i j =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmj := hval j
      have hmjj := hval (c.mem j)
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | store i j =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmi := hval i
      have hmj := hval j
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | jz i l =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hl : logLen l ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmi := hval i
      simp only [step, stepCost, hpc]
      constructor
      · split_ifs <;> exact hm1
      · omega

private theorem run_memLogBound_and_cost (P : List Instr) :
    ∀ (t : ℕ) (c : Config) (L : ℕ),
      memLogBound c.mem L → logLen (progConstBound P) ≤ L → 1 ≤ L →
      memLogBound (run P c t).mem (L + t) ∧ runCost P c t ≤ t * (1 + 7 * (L + t)) := by
  intro t
  induction t with
  | zero =>
    intro c L hm _ _
    simp [run, runCost, hm]
  | succ t ih =>
    intro c L hm hP hL
    have ⟨hm1, hc1⟩ := step_memLogBound_and_cost P c L hm hP hL
    have ⟨hm2, hc2⟩ := ih (step P c) (L + 1) hm1 (by omega) (by omega)
    rw [run, runCost]
    have hL1 : L + 1 + t = L + (t + 1) := by omega
    rw [hL1] at hm2 hc2
    refine ⟨hm2, ?_⟩
    have hstep : 1 + 7 * (L + 1) ≤ 1 + 7 * (L + (t + 1)) := by omega
    have hmul : (t + 1) * (1 + 7 * (L + (t + 1))) =
        (1 + 7 * (L + (t + 1))) + t * (1 + 7 * (L + (t + 1))) := by ring
    omega

private theorem run_add (P : List Instr) (c : Config) (t₁ t₂ : ℕ) :
    run P c (t₁ + t₂) = run P (run P c t₁) t₂ := by
  induction t₁ generalizing c with
  | zero => simp [run]
  | succ t₁ ih =>
    rw [Nat.succ_add, run, run]
    exact ih (step P c)

private theorem step_of_halted (P : List Instr) (c : Config) (h : IsHalted P c) :
    step P c = c := by
  rcases h with h | h <;> simp [step, h]

private theorem run_of_halted (P : List Instr) (c : Config) (h : IsHalted P c) (k : ℕ) :
    run P c k = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, step_of_halted P c h, ih]

private theorem run_eq_min_of_halted (P : List Instr) (c : Config) (T : ℕ)
    (hHalt : IsHalted P (run P c T)) (t : ℕ) :
    run P c t = run P c (min t T) := by
  by_cases hle : t ≤ T
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (by omega)]
    have hsplit : t = T + (t - T) := by omega
    rw [hsplit, run_add, run_of_halted P _ hHalt]

private theorem step_diff_at_most_one (P : List Instr) (c : Config) :
    ∃ a : ℕ, ∀ i, i ≠ a → (step P c).mem i = c.mem i := by
  cases hpc : P[c.pc]? with
  | none => exact ⟨0, fun _ _ => by simp [step, hpc]⟩
  | some ins =>
    cases ins with
    | halt => exact ⟨0, fun _ _ => by simp [step, hpc]⟩
    | const i v => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | add i j k => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | sub i j k => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | half i j => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | load i j => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | store i j => exact ⟨c.mem i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | jz i l =>
      refine ⟨0, fun x _ => ?_⟩
      simp only [step, hpc]
      split_ifs <;> rfl

private theorem run_written_set (P : List Instr) :
    ∀ (t : ℕ) (c : Config),
      ∃ W : Finset ℕ, W.card ≤ t ∧
        ∀ k ≤ t, ∀ i, (run P c k).mem i ≠ c.mem i → i ∈ W := by
  intro t
  induction t with
  | zero =>
    intro c
    exact ⟨∅, le_rfl, fun k hk i hne => by
      have hk0 : k = 0 := by omega
      subst hk0; exact absurd rfl hne⟩
  | succ t ih =>
    intro c
    obtain ⟨a, ha⟩ := step_diff_at_most_one P c
    obtain ⟨W', hW'card, hW'mem⟩ := ih (step P c)
    refine ⟨insert a W', ?_, ?_⟩
    · exact le_trans (Finset.card_insert_le a W') (by omega)
    · intro k hk i hne
      cases k with
      | zero => exact absurd rfl hne
      | succ k' =>
        rw [run] at hne
        by_cases hstep : (run P (step P c) k').mem i = (step P c).mem i
        · have hne' : (step P c).mem i ≠ c.mem i := by rw [← hstep]; exact hne
          by_cases hia : i = a
          · subst hia; exact Finset.mem_insert_self _ _
          · exact absurd (ha i hia) hne'
        · exact Finset.mem_insert_of_mem (hW'mem k' (by omega) i hstep)

private theorem runsWithin_of_steps (P : List Instr) (input : List ℕ) (M T L0 : ℕ)
    (Q : (ℕ → ℕ) → Prop)
    (hM : ∀ i, inputMem input i ≤ M)
    (hL0_const : logLen (progConstBound P) ≤ L0)
    (hL0_len : logLen input.length ≤ L0)
    (hL0_val : logLen M ≤ L0)
    (hL0_pos : 1 ≤ L0)
    (hHalt : IsHalted P (run P ⟨0, inputMem input⟩ T))
    (hQ : Q (run P ⟨0, inputMem input⟩ T).mem)
    (B : ℕ)
    (hB_time : T * (1 + 7 * (L0 + T)) ≤ B)
    (hB_space : (input.length + T) * (2 * (L0 + T)) ≤ B) :
    RunsWithin P input (B : ℝ) Q := by
  have hm0 : memLogBound (inputMem input) L0 := by
    intro i hi
    have hlt : i < input.length := by
      by_contra hge
      have hge' : input.length ≤ i := Nat.le_of_not_lt hge
      have h0 : inputMem input i = 0 := by
        simp [inputMem, List.getElem?_eq_none hge']
      exact hi h0
    exact ⟨le_trans (logLen_mono (Nat.le_of_lt hlt)) hL0_len,
           le_trans (logLen_mono (hM i)) hL0_val⟩
  have hfloor : ⌊(B : ℝ)⌋₊ = B := Nat.floor_natCast B
  rw [RunsWithin, hfloor]
  constructor
  · -- HaltsWithin
    have ⟨_, hcost⟩ := run_memLogBound_and_cost P T ⟨0, inputMem input⟩ L0 hm0 hL0_const hL0_pos
    exact ⟨T, hHalt, le_trans hcost hB_time, hQ⟩
  · -- SpaceWithin
    classical
    obtain ⟨W, hWcard, hWmem⟩ := run_written_set P T ⟨0, inputMem input⟩
    let s0 : Finset ℕ := Finset.range input.length ∪ W
    let s : Finset ℕ := s0.filter (fun i => ∃ k ≤ T, (run P ⟨0, inputMem input⟩ k).mem i ≠ 0)
    let b : ℕ → ℕ := fun i => (Finset.range (T + 1)).sup (fun k => (run P ⟨0, inputMem input⟩ k).mem i)
    refine ⟨s, b, ?_, ?_, ?_⟩
    · intro t i hne
      have heq := run_eq_min_of_halted P ⟨0, inputMem input⟩ T hHalt t
      rw [heq] at hne
      set k := min t T
      have hk : k ≤ T := Nat.min_le_right t T
      refine Finset.mem_filter.mpr ⟨?_, ⟨k, hk, hne⟩⟩
      by_cases h0 : inputMem input i = 0
      · have hdiff : (run P ⟨0, inputMem input⟩ k).mem i ≠ inputMem input i := by
          rw [h0]; exact hne
        exact Finset.mem_union_right _ (hWmem k hk i hdiff)
      · have hlt : i < input.length := by
          by_contra hge
          have hge' : input.length ≤ i := Nat.le_of_not_lt hge
          exact h0 (by simp [inputMem, List.getElem?_eq_none hge'])
        exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · intro t i
      have heq := run_eq_min_of_halted P ⟨0, inputMem input⟩ T hHalt t
      rw [heq]
      exact Finset.le_sup (f := fun k => (run P ⟨0, inputMem input⟩ k).mem i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right t T)))
    · have hterm : ∀ i ∈ s, logLen i + logLen (b i) ≤ 2 * (L0 + T) := by
        intro i hi
        obtain ⟨_, k, hk, hkne⟩ := Finset.mem_filter.mp hi
        have hmi := (run_memLogBound_and_cost P k ⟨0, inputMem input⟩ L0 hm0 hL0_const hL0_pos).1 i hkne
        have hli : logLen i ≤ L0 + T := le_trans hmi.1 (by omega)
        have hlb : logLen (b i) ≤ L0 + T := by
          have hne_range : (Finset.range (T + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
          obtain ⟨k', hk'mem, hk'eq⟩ :=
            Finset.exists_mem_eq_sup (Finset.range (T + 1)) hne_range
              (fun k => (run P ⟨0, inputMem input⟩ k).mem i)
          have hk' : k' ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'mem)
          have hmb := (run_memLogBound_and_cost P k' ⟨0, inputMem input⟩ L0 hm0 hL0_const hL0_pos).1
          dsimp only [b]
          rw [hk'eq]
          exact le_trans (memLogBound_val hmb (by omega) i) (by omega)
        omega
      have hsum : ∑ i ∈ s, (logLen i + logLen (b i)) ≤ s.card * (2 * (L0 + T)) := by
        calc ∑ i ∈ s, (logLen i + logLen (b i))
            ≤ ∑ _i ∈ s, (2 * (L0 + T)) := Finset.sum_le_sum hterm
          _ = s.card * (2 * (L0 + T)) := by simp
      have hscard : s.card ≤ input.length + T := by
        calc s.card ≤ s0.card := Finset.card_filter_le _ _
          _ ≤ (Finset.range input.length).card + W.card := Finset.card_union_le _ _
          _ = input.length + W.card := by simp
          _ ≤ input.length + T := by omega
      exact le_trans hsum (le_trans (Nat.mul_le_mul_right _ hscard) hB_space)

/-! ## Layer B: Structured RAM Combinators (`Stmt`, `compile`, `Exec`) -/

private inductive Stmt where
  | nop
  | op (i : Instr)
  | seq (s₁ s₂ : Stmt)
  | ifz (r : ℕ) (t e : Stmt)
  | whileNZ (r : ℕ) (body : Stmt)

private def Stmt.len : Stmt → ℕ
  | .nop => 0
  | .op _ => 1
  | .seq s₁ s₂ => s₁.len + s₂.len
  | .ifz _ t e => 1 + e.len + 1 + t.len
  | .whileNZ _ body => 1 + body.len + 1

private def Stmt.compile (rz : ℕ) (base : ℕ) : Stmt → List Instr
  | .nop => []
  | .op i => [i]
  | .seq s₁ s₂ =>
    s₁.compile rz base ++ s₂.compile rz (base + s₁.len)
  | .ifz r t e =>
    let tBase := base + 1 + e.len + 1
    [.jz r tBase] ++ e.compile rz (base + 1) ++ [.jz rz (tBase + t.len)] ++ t.compile rz tBase
  | .whileNZ r body =>
    let exitPC := base + 1 + body.len + 1
    [.jz r exitPC] ++ body.compile rz (base + 1) ++ [.jz rz base]

private theorem Stmt.compile_length (rz : ℕ) (s : Stmt) :
    ∀ base, (s.compile rz base).length = s.len := by
  induction s with
  | nop => intro base; rfl
  | op _ => intro base; rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    intro base
    simp only [Stmt.compile, Stmt.len, List.length_append, ih₁, ih₂]
  | ifz r t e iht ihe =>
    intro base
    simp only [Stmt.compile, Stmt.len, List.length_append, List.length_singleton, iht, ihe]
  | whileNZ r body ihb =>
    intro base
    simp only [Stmt.compile, Stmt.len, List.length_append, List.length_singleton, ihb]

private def HasCodeAt (P : List Instr) (base : ℕ) (code : List Instr) : Prop :=
  ∀ k (hk : k < code.length), P[base + k]? = some code[k]

private theorem hasCodeAt_append_left {P : List Instr} {base : ℕ} {c₁ c₂ : List Instr}
    (h : HasCodeAt P base (c₁ ++ c₂)) : HasCodeAt P base c₁ := by
  intro k hk
  have hlt : k < (c₁ ++ c₂).length := by simp; omega
  have hget := h k hlt
  simp only [List.getElem_append_left hk] at hget
  exact hget

private theorem hasCodeAt_append_right {P : List Instr} {base : ℕ} {c₁ c₂ : List Instr}
    (h : HasCodeAt P base (c₁ ++ c₂)) : HasCodeAt P (base + c₁.length) c₂ := by
  intro k hk
  have hlt : c₁.length + k < (c₁ ++ c₂).length := by simp; omega
  have hget := h (c₁.length + k) hlt
  rw [← Nat.add_assoc] at hget
  have hge : c₁.length ≤ c₁.length + k := Nat.le_add_right _ _
  rw [List.getElem_append_right hge] at hget
  simpa using hget

private theorem hasCodeAt_head {P : List Instr} {base : ℕ} {ins : Instr} {rest : List Instr}
    (h : HasCodeAt P base ([ins] ++ rest)) : P[base]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

private theorem hasCodeAt_single {P : List Instr} {base : ℕ} {ins : Instr}
    (h : HasCodeAt P base [ins]) : P[base]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

private theorem hasCodeAt_self_append (c rest : List Instr) :
    HasCodeAt (c ++ rest) 0 c := by
  intro k hk
  simp only [Nat.zero_add]
  have hlt : k < (c ++ rest).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_append_left hk]

private def Exec (P : List Instr) (rz base : ℕ) (s : Stmt) (m₁ m₂ : ℕ → ℕ) (t : ℕ) : Prop :=
  run P ⟨base, m₁⟩ t = ⟨base + s.len, m₂⟩

private theorem exec_nop {P : List Instr} {rz base : ℕ} (m : ℕ → ℕ) :
    Exec P rz base .nop m m 0 := by
  simp [Exec, Stmt.len, run]

private theorem exec_const {P : List Instr} {rz base i v : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.const i v)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.const i v)) m (Function.update m i v) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_add {P : List Instr} {rz base i j k : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.add i j k)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.add i j k)) m (Function.update m i (m j + m k)) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_sub {P : List Instr} {rz base i j k : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.sub i j k)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.sub i j k)) m (Function.update m i (m j - m k)) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_load {P : List Instr} {rz base i j : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.load i j)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.load i j)) m (Function.update m i (m (m j))) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_store {P : List Instr} {rz base i j : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.store i j)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.store i j)) m (Function.update m (m i) (m j)) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_seq {P : List Instr} {rz base : ℕ} {s₁ s₂ : Stmt}
    {m₁ m₂ m₃ : ℕ → ℕ} {t₁ t₂ : ℕ}
    (h₁ : Exec P rz base s₁ m₁ m₂ t₁)
    (h₂ : Exec P rz (base + s₁.len) s₂ m₂ m₃ t₂) :
    Exec P rz base (.seq s₁ s₂) m₁ m₃ (t₁ + t₂) := by
  unfold Exec at h₁ h₂ ⊢
  rw [run_add, h₁, h₂]
  simp [Stmt.len, Nat.add_assoc]

private theorem hasCodeAt_seq_left {P : List Instr} {rz base : ℕ} {s₁ s₂ : Stmt}
    (hc : HasCodeAt P base ((Stmt.seq s₁ s₂).compile rz base)) :
    HasCodeAt P base (s₁.compile rz base) :=
  hasCodeAt_append_left hc

private theorem hasCodeAt_seq_right {P : List Instr} {rz base : ℕ} {s₁ s₂ : Stmt}
    (hc : HasCodeAt P base ((Stmt.seq s₁ s₂).compile rz base)) :
    HasCodeAt P (base + s₁.len) (s₂.compile rz (base + s₁.len)) := by
  have h := hasCodeAt_append_right hc
  rwa [Stmt.compile_length] at h

private theorem hasCodeAt_ifz_else {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base)) :
    HasCodeAt P (base + 1) (e.compile rz (base + 1)) := by
  simp only [Stmt.compile, List.append_assoc] at hc
  exact hasCodeAt_append_left (hasCodeAt_append_right hc)

private theorem hasCodeAt_ifz_then {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base)) :
    HasCodeAt P (base + 1 + e.len + 1) (t.compile rz (base + 1 + e.len + 1)) := by
  simp only [Stmt.compile] at hc
  have h1 := hasCodeAt_append_right hc
  have hlen : base + (([Instr.jz r (base + 1 + e.len + 1)] ++ e.compile rz (base + 1)) ++
      [Instr.jz rz (base + 1 + e.len + 1 + t.len)]).length = base + 1 + e.len + 1 := by
    simp only [List.length_append, List.length_singleton, Stmt.compile_length]; omega
  rw [hlen] at h1
  exact h1

private theorem exec_ifz_zero {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    {m₁ m₂ : ℕ → ℕ} {tt : ℕ}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base))
    (hr : m₁ r = 0)
    (ht : Exec P rz (base + 1 + e.len + 1) t m₁ m₂ tt) :
    Exec P rz base (.ifz r t e) m₁ m₂ (1 + tt) := by
  have h0 : P[base]? = some (.jz r (base + 1 + e.len + 1)) := by
    simp only [Stmt.compile, List.append_assoc] at hc
    exact hasCodeAt_head hc
  unfold Exec at ht ⊢
  rw [run_add]
  have hstep1 : run P ⟨base, m₁⟩ 1 = ⟨base + 1 + e.len + 1, m₁⟩ := by
    simp [run, step, h0, hr]
  rw [hstep1, ht]
  congr 1
  simp only [Stmt.len]
  omega

private theorem exec_ifz_nz {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    {m₁ m₂ : ℕ → ℕ} {te : ℕ}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base))
    (hr : m₁ r ≠ 0)
    (he : Exec P rz (base + 1) e m₁ m₂ te)
    (hz : m₂ rz = 0) :
    Exec P rz base (.ifz r t e) m₁ m₂ (1 + te + 1) := by
  have h0 : P[base]? = some (.jz r (base + 1 + e.len + 1)) := by
    simp only [Stmt.compile, List.append_assoc] at hc
    exact hasCodeAt_head hc
  set tBase := base + 1 + e.len + 1
  have hjmp : P[base + 1 + e.len]? = some (.jz rz (tBase + t.len)) := by
    simp only [Stmt.compile] at hc
    have h1 := hasCodeAt_append_left hc
    have h2 := hasCodeAt_append_right h1
    have h3 := hasCodeAt_single h2
    have hidx : base + ([Instr.jz r tBase] ++ e.compile rz (base + 1)).length = base + 1 + e.len := by
      simp only [List.length_append, List.length_singleton, Stmt.compile_length]; omega
    change P[base + ([Instr.jz r tBase] ++ e.compile rz (base + 1)).length]? = some (.jz rz (tBase + t.len)) at h3
    rw [hidx] at h3
    exact h3
  unfold Exec at he ⊢
  rw [run_add, run_add]
  have hstep1 : run P ⟨base, m₁⟩ 1 = ⟨base + 1, m₁⟩ := by
    simp [run, step, h0, hr]
  rw [hstep1, he]
  have hstep2 : run P ⟨base + 1 + e.len, m₂⟩ 1 = ⟨tBase + t.len, m₂⟩ := by
    simp [run, step, hjmp, hz]
  rw [hstep2]
  congr 1
  simp only [Stmt.len, tBase]
  omega

private theorem hasCodeAt_while_body {P : List Instr} {rz base r : ℕ} {body : Stmt}
    (hc : HasCodeAt P base ((Stmt.whileNZ r body).compile rz base)) :
    HasCodeAt P (base + 1) (body.compile rz (base + 1)) := by
  simp only [Stmt.compile, List.append_assoc] at hc
  exact hasCodeAt_append_left (hasCodeAt_append_right hc)

private theorem exec_whileNZ {P : List Instr} {rz base r : ℕ} {body : Stmt}
    (hc : HasCodeAt P base ((Stmt.whileNZ r body).compile rz base))
    (Inv : (ℕ → ℕ) → Prop) (rank : (ℕ → ℕ) → ℕ) (stepBound : ℕ)
    (hstep : ∀ m, Inv m → m r ≠ 0 →
      ∃ m' tb, Exec P rz (base + 1) body m m' tb ∧ tb ≤ stepBound ∧
        Inv m' ∧ m' rz = 0 ∧ rank m' < rank m) :
    ∀ k m, Inv m → rank m ≤ k →
      ∃ m' t, Exec P rz base (.whileNZ r body) m m' t ∧
        t ≤ k * (stepBound + 2) + 1 ∧ Inv m' ∧ m' r = 0 := by
  set exitPC := base + 1 + body.len + 1
  have h0 : P[base]? = some (.jz r exitPC) := by
    simp only [Stmt.compile, List.append_assoc] at hc
    exact hasCodeAt_head hc
  have hback : P[base + 1 + body.len]? = some (.jz rz base) := by
    simp only [Stmt.compile] at hc
    have h1 := hasCodeAt_append_right hc
    have h2 := hasCodeAt_single h1
    have hidx : base + ([Instr.jz r exitPC] ++ body.compile rz (base + 1)).length = base + 1 + body.len := by
      simp only [List.length_append, List.length_singleton, Stmt.compile_length]; omega
    change P[base + ([Instr.jz r exitPC] ++ body.compile rz (base + 1)).length]? = some (.jz rz base) at h2
    rw [hidx] at h2
    exact h2
  have hlen : base + (Stmt.whileNZ r body).len = exitPC := by
    simp only [Stmt.len, exitPC]; omega
  intro k
  induction k with
  | zero =>
    intro m hm hrank
    by_cases hr : m r = 0
    · refine ⟨m, 1, ?_, by omega, hm, hr⟩
      unfold Exec; rw [hlen]
      simp [run, step, h0, hr]
    · obtain ⟨m', _, _, _, _, _, hlt⟩ := hstep m hm hr
      omega
  | succ k ih =>
    intro m hm hrank
    by_cases hr : m r = 0
    · refine ⟨m, 1, ?_, by omega, hm, hr⟩
      unfold Exec; rw [hlen]
      simp [run, step, h0, hr]
    · obtain ⟨m₁, tb, hbody, htb, hm₁, hrz₁, hlt⟩ := hstep m hm hr
      obtain ⟨m₂, trec, hrec, htrec, hm₂, hr₂⟩ := ih m₁ hm₁ (by omega)
      refine ⟨m₂, 1 + tb + 1 + trec, ?_, ?_, hm₂, hr₂⟩
      · unfold Exec at hbody hrec ⊢
        rw [run_add, run_add, run_add]
        have hs1 : run P ⟨base, m⟩ 1 = ⟨base + 1, m⟩ := by simp [run, step, h0, hr]
        rw [hs1, hbody]
        have hs2 : run P ⟨base + 1 + body.len, m₁⟩ 1 = ⟨base, m₁⟩ := by
          simp [run, step, hback, hrz₁]
        rw [hs2, hrec]
      · have hmul : (k + 1) * (stepBound + 2) + 1 = k * (stepBound + 2) + 1 + (stepBound + 2) := by ring
        omega


private theorem exec_add_val {P : List Instr} {rz base rDst rA rB val : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.add rDst rA rB)).compile rz base))
    (m : ℕ → ℕ) (hv : m rA + m rB = val) :
    Exec P rz base (.op (.add rDst rA rB)) m (Function.update m rDst val) 1 := by
  rw [← hv]; exact exec_add hc m

private theorem exec_sub_val {P : List Instr} {rz base rDst rA rB val : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.sub rDst rA rB)).compile rz base))
    (m : ℕ → ℕ) (hv : m rA - m rB = val) :
    Exec P rz base (.op (.sub rDst rA rB)) m (Function.update m rDst val) 1 := by
  rw [← hv]; exact exec_sub hc m

private theorem exec_load_val {P : List Instr} {rz base rDst rAddr val : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.load rDst rAddr)).compile rz base))
    (m : ℕ → ℕ) (hv : m (m rAddr) = val) :
    Exec P rz base (.op (.load rDst rAddr)) m (Function.update m rDst val) 1 := by
  rw [← hv]; exact exec_load hc m

private theorem exec_store_val {P : List Instr} {rz base rAddr rVal addr val : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.store rAddr rVal)).compile rz base))
    (m : ℕ → ℕ) (ha : m rAddr = addr) (hv : m rVal = val) :
    Exec P rz base (.op (.store rAddr rVal)) m (Function.update m addr val) 1 := by
  rw [← ha, ← hv]; exact exec_store hc m

private def seqList : List Stmt → Stmt
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (seqList ss)

/-! ## Input Encoding Lemmas (`encodeGraph`) -/

private theorem flatMap_getElem_of_length {α β : Type} (l : List β) (f : β → List α) (m : ℕ)
    (hlen : ∀ x ∈ l, (f x).length = m) :
    (l.flatMap f).length = l.length * m ∧
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < m) (h : i * m + j < (l.flatMap f).length),
      (l.flatMap f)[i * m + j] = (f l[i])[j]'(by rw [hlen l[i] (List.getElem_mem hi)]; exact hj) := by
  induction l with
  | nil =>
    exact ⟨by simp, fun i _ hi => by simp at hi⟩
  | cons a t ih =>
    have ha : (f a).length = m := hlen a (by simp)
    have ⟨ht_len, ht_get⟩ := ih (fun x hx => hlen x (by simp [hx]))
    refine ⟨by simp [List.flatMap_cons, ha, ht_len, Nat.succ_mul, Nat.add_comm], ?_⟩
    intro i j hi hj h
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (f a).length ≤ (i' + 1) * m + j := by rw [ha, Nat.succ_mul]; omega
      rw [List.getElem_append_right hge]
      have hsub : (i' + 1) * m + j - (f a).length = i' * m + j := by rw [ha, Nat.succ_mul]; omega
      simp only [hsub]
      exact ht_get i' j (by simpa using hi) hj (by
        rw [ht_len]
        have hi' : i' < t.length := by simpa using hi
        calc i' * m + j < i' * m + m := by omega
          _ = (i' + 1) * m := by ring
          _ ≤ t.length * m := Nat.mul_le_mul_right m (by omega))

private theorem encodeGraph_len {n : ℕ} (G : SimpleGraph (Fin n)) :
    (encodeGraph G).length = 2 + n * n := by
  classical
  simp [encodeGraph, List.length_flatMap]; omega

private theorem indicator_len {n : ℕ} (S : Finset (Fin n)) : (indicator S).length = n := by
  simp [indicator]

private theorem tabulate_len {n : ℕ} (g : Fin n → ℕ) : (tabulate g).length = n := by
  simp [tabulate]

private theorem encodeGraph_get0 {n : ℕ} (G : SimpleGraph (Fin n)) :
    inputMem (encodeGraph G) 0 = n := by
  classical
  simp [inputMem, encodeGraph]

private theorem encodeGraph_get1 {n : ℕ} (G : SimpleGraph (Fin n)) :
    inputMem (encodeGraph G) 1 = 0 := by
  classical
  simp [inputMem, encodeGraph]

private theorem encodeGraph_get_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    inputMem (encodeGraph G) (2 + u.val * n + v.val) =
      @ite ℕ (G.Adj u v) (Classical.propDecidable _) 1 0 := by
  classical
  have hlt_mat : u.val * n + v.val < n * n := by
    have hu := u.isLt; have hv := v.isLt
    calc u.val * n + v.val < u.val * n + n := by omega
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have hlt : 2 + u.val * n + v.val < (encodeGraph G).length := by
    rw [encodeGraph_len]; omega
  rw [inputMem, List.getD_eq_getElem _ _ hlt]
  simp only [encodeGraph]
  have hge : ([n, 0] : List ℕ).length ≤ 2 + u.val * n + v.val := by simp; omega
  rw [List.getElem_append_right hge]
  have hsub : 2 + u.val * n + v.val - ([n, 0] : List ℕ).length = u.val * n + v.val := by simp; omega
  simp only [hsub]
  have hfm := flatMap_getElem_of_length (List.finRange n)
    (fun i => (List.finRange n).map (fun j => if G.Adj i j then 1 else 0)) n
    (fun x _ => by simp)
  have hget := hfm.2 u.val v.val (by simp) v.isLt (by rw [hfm.1]; simp; exact hlt_mat)
  rw [hget]
  simp only [List.getElem_map, List.getElem_finRange]
  congr 1

private theorem encodeGraph_get2 {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    inputMem (encodeGraph G) 2 = 0 := by
  have h := encodeGraph_get_adj G ⟨0, hn⟩ ⟨0, hn⟩
  simp only [Nat.zero_mul, Nat.add_zero] at h
  rw [h]
  simp

private theorem encodeGraph_get_ge {n : ℕ} (G : SimpleGraph (Fin n)) {a : ℕ} (ha : 2 + n * n ≤ a) :
    inputMem (encodeGraph G) a = 0 := by
  rw [inputMem, List.getD_eq_default]
  rw [encodeGraph_len]; omega

private theorem encodeGraph_le_one {n : ℕ} (G : SimpleGraph (Fin n)) {a : ℕ} (ha : 2 ≤ a) :
    inputMem (encodeGraph G) a ≤ 1 := by
  by_cases hlt : a < 2 + n * n
  · have hn : 1 ≤ n := by
      by_contra h0; have : n = 0 := by omega
      subst this; omega
    have hq : (a - 2) / n < n := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hr : (a - 2) % n < n := Nat.mod_lt _ (by omega)
    let u : Fin n := ⟨(a - 2) / n, hq⟩
    let v : Fin n := ⟨(a - 2) % n, hr⟩
    have ha_eq : a = 2 + u.val * n + v.val := by
      have hdm := Nat.div_add_mod (a - 2) n
      dsimp [u, v]; rw [Nat.mul_comm]; omega
    rw [ha_eq, encodeGraph_get_adj G u v]
    split_ifs <;> omega
  · rw [encodeGraph_get_ge G (by omega)]; omega

private theorem encodeGraph_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) :
    inputMem (encodeGraph G) a ≤ n := by
  rcases a with _ | _ | a'
  · rw [encodeGraph_get0]
  · rw [encodeGraph_get1]; exact Nat.zero_le n
  · by_cases hlt : a' + 2 < 2 + n * n
    · have hn : 1 ≤ n := by
        by_contra h0; have : n = 0 := by omega
        subst this; omega
      exact le_trans (encodeGraph_le_one G (by omega)) hn
    · rw [encodeGraph_get_ge G (by omega)]; exact Nat.zero_le n

/-! ## Layer C: 1-to-5 Matching, Layered Reachability, Augmentation & Duality -/

private structure MatchingInv {n : ℕ} (G : SimpleGraph (Fin n))
    (matched mateL degR : Fin n → ℕ) : Prop where
  matched_le : ∀ u : Fin n, matched u ≤ 1
  mate_lt : ∀ u : Fin n, mateL u < n
  mate_adj : ∀ u : Fin n, matched u = 1 → G.Adj u ⟨mateL u, mate_lt u⟩
  deg_eq : ∀ v : Fin n,
    degR v = (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = v.val)).card
  deg_le : ∀ v : Fin n, degR v ≤ 5

private def matchCount {n : ℕ} (matched : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => matched u = 1)).card

private theorem matchCount_le {n : ℕ} (matched : Fin n → ℕ) : matchCount matched ≤ n := by
  calc matchCount matched ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

private theorem matchingInv_init {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    MatchingInv G (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  matched_le := fun _ => by omega
  mate_lt := fun _ => hn
  mate_adj := fun _ h => by omega
  deg_eq := fun _ => by simp
  deg_le := fun _ => by omega

private def ReachClosedLR {n : ℕ} (G : SimpleGraph (Fin n)) (visL visR : Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, visL u = 1 → G.Adj u v → visR v = 1

private def ReachClosedRL {n : ℕ} (matched mateL visL visR : Fin n → ℕ) : Prop :=
  ∀ u : Fin n, matched u = 1 → ∀ hm : mateL u < n, visR ⟨mateL u, hm⟩ = 1 → visL u = 1

private def ReachDone {n : ℕ} (G : SimpleGraph (Fin n)) (matched mateL visL visR : Fin n → ℕ) : Prop :=
  ReachClosedLR G visL visR ∧ ReachClosedRL matched mateL visL visR

private structure ReachRanks {n : ℕ} (G : SimpleGraph (Fin n))
    (matched mateL visL visR parR rankL rankR : Fin n → ℕ) (wL wR : ℕ) : Prop where
  visL_le : ∀ u, visL u ≤ 1
  visR_le : ∀ v, visR v ≤ 1
  unmatched_vis : ∀ u, matched u = 0 → visL u = 1
  parR_lt : ∀ v, visR v = 1 → parR v < n
  parR_spec : ∀ v (hv : visR v = 1), visL ⟨parR v, parR_lt v hv⟩ = 1 ∧ G.Adj ⟨parR v, parR_lt v hv⟩ v
  rankL_le : ∀ u, visL u = 1 → rankL u ≤ wL
  rankR_le : ∀ v, visR v = 1 → rankR v ≤ wR
  rank_parR : ∀ v (hv : visR v = 1), rankL ⟨parR v, parR_lt v hv⟩ < rankR v
  rank_mate : ∀ u, visL u = 1 → matched u = 1 → ∀ hm : mateL u < n,
    visR ⟨mateL u, hm⟩ = 1 ∧ rankR ⟨mateL u, hm⟩ ≤ rankL u

private theorem reachRanks_init {n : ℕ} (G : SimpleGraph (Fin n))
    {matched mateL degR : Fin n → ℕ} (hm : MatchingInv G matched mateL degR)
    (parR : Fin n → ℕ) :
    ReachRanks G matched mateL (fun u => 1 - matched u) (fun _ => 0) parR
      (fun _ => 0) (fun _ => 0) 0 0 ∧
    ReachClosedRL matched mateL (fun u => 1 - matched u) (fun _ => 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u; omega
  · intro v; omega
  · intro u h; omega
  · intro v hv; omega
  · intro v hv; omega
  · intro u _; omega
  · intro v hv; omega
  · intro v hv; omega
  · intro u h1 h2 _; have := hm.matched_le u; omega
  · intro u _ _ h; simp at h

private theorem reachRanks_widen_R {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched mateL visL visR parR rankL rankR : Fin n → ℕ} {w : ℕ}
    (hr : ReachRanks G matched mateL visL visR parR rankL rankR w w) :
    ReachRanks G matched mateL visL visR parR rankL rankR w (w + 1) where
  visL_le := hr.visL_le
  visR_le := hr.visR_le
  unmatched_vis := hr.unmatched_vis
  parR_lt := hr.parR_lt
  parR_spec := hr.parR_spec
  rankL_le := hr.rankL_le
  rankR_le := fun v hv => le_trans (hr.rankR_le v hv) (Nat.le_succ w)
  rank_parR := hr.rank_parR
  rank_mate := hr.rank_mate

private theorem reachRanks_stepLR {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched mateL visL visR parR rankL rankR : Fin n → ℕ} {w : ℕ}
    (hr : ReachRanks G matched mateL visL visR parR rankL rankR w (w + 1))
    {u v : Fin n} (hu : visL u = 1) (hadj : G.Adj u v) (hv0 : visR v = 0) :
    ReachRanks G matched mateL visL (Function.update visR v 1) (Function.update parR v u.val)
      rankL (Function.update rankR v (w + 1)) w (w + 1) := by
  have hpar_lt : ∀ x, Function.update visR v 1 x = 1 → Function.update parR v u.val x < n := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv; simp [u.isLt]
    · simp only [Function.update_of_ne hxv] at hx ⊢
      exact hr.parR_lt x hx
  refine ⟨hr.visL_le, ?_, hr.unmatched_vis, hpar_lt, ?_, hr.rankL_le, ?_, ?_, ?_⟩
  · intro x; by_cases hxv : x = v
    · subst hxv; simp
    · simp [Function.update_of_ne hxv, hr.visR_le x]
  · intro x hx
    by_cases hxv : x = v
    · subst hxv
      have heq : (⟨Function.update parR x u.val x, hpar_lt x hx⟩ : Fin n) = u := by
        apply Fin.ext; simp
      rw [heq]; exact ⟨hu, hadj⟩
    · have hx' : visR x = 1 := by simpa [Function.update_of_ne hxv] using hx
      have heq : (⟨Function.update parR v u.val x, hpar_lt x hx⟩ : Fin n) =
          ⟨parR x, hr.parR_lt x hx'⟩ := by
        apply Fin.ext; simp [Function.update_of_ne hxv]
      rw [heq]; exact hr.parR_spec x hx'
  · intro x hx
    by_cases hxv : x = v
    · subst hxv; simp
    · simp only [Function.update_of_ne hxv] at hx ⊢
      exact hr.rankR_le x hx
  · intro x hx
    by_cases hxv : x = v
    · subst hxv
      have heq : (⟨Function.update parR x u.val x, hpar_lt x hx⟩ : Fin n) = u := by
        apply Fin.ext; simp
      rw [heq]; simp only [Function.update_self]
      have := hr.rankL_le u hu; omega
    · have hx' : visR x = 1 := by simpa [Function.update_of_ne hxv] using hx
      have heq : (⟨Function.update parR v u.val x, hpar_lt x hx⟩ : Fin n) =
          ⟨parR x, hr.parR_lt x hx'⟩ := by
        apply Fin.ext; simp [Function.update_of_ne hxv]
      rw [heq, Function.update_of_ne hxv]
      exact hr.rank_parR x hx'
  · intro x hx hmx hlt
    have ⟨hvis, hle⟩ := hr.rank_mate x hx hmx hlt
    have hne : (⟨mateL x, hlt⟩ : Fin n) ≠ v := by
      intro heq; rw [heq] at hvis; omega
    simp only [Function.update_of_ne hne]
    exact ⟨hvis, hle⟩

private theorem reachRanks_widen_L {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched mateL visL visR parR rankL rankR : Fin n → ℕ} {w : ℕ}
    (hr : ReachRanks G matched mateL visL visR parR rankL rankR w (w + 1)) :
    ReachRanks G matched mateL visL visR parR rankL rankR (w + 1) (w + 1) where
  visL_le := hr.visL_le
  visR_le := hr.visR_le
  unmatched_vis := hr.unmatched_vis
  parR_lt := hr.parR_lt
  parR_spec := hr.parR_spec
  rankL_le := fun u hu => le_trans (hr.rankL_le u hu) (Nat.le_succ w)
  rankR_le := hr.rankR_le
  rank_parR := hr.rank_parR
  rank_mate := hr.rank_mate

private theorem reachRanks_stepRL {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched mateL visL visR parR rankL rankR : Fin n → ℕ} {w : ℕ}
    (hr : ReachRanks G matched mateL visL visR parR rankL rankR (w + 1) (w + 1))
    {u : Fin n} (hu0 : visL u = 0) (hmu : matched u = 1)
    (hlt_u : mateL u < n) (hv1 : visR ⟨mateL u, hlt_u⟩ = 1) :
    ReachRanks G matched mateL (Function.update visL u 1) visR parR
      (Function.update rankL u (w + 1)) rankR (w + 1) (w + 1) := by
  refine ⟨?_, hr.visR_le, ?_, hr.parR_lt, ?_, ?_, hr.rankR_le, ?_, ?_⟩
  · intro x; by_cases hxu : x = u
    · subst hxu; simp
    · simp [Function.update_of_ne hxu, hr.visL_le x]
  · intro x hx
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [Function.update_of_ne hxu, hr.unmatched_vis x hx]
  · intro v hv
    have ⟨hvis, hadj⟩ := hr.parR_spec v hv
    have hne : (⟨parR v, hr.parR_lt v hv⟩ : Fin n) ≠ u := by
      intro heq; rw [heq] at hvis; omega
    exact ⟨by simp [Function.update_of_ne hne, hvis], hadj⟩
  · intro x hx
    by_cases hxu : x = u
    · subst hxu; simp
    · simp only [Function.update_of_ne hxu] at hx ⊢
      exact hr.rankL_le x hx
  · intro v hv
    have ⟨hvis, _⟩ := hr.parR_spec v hv
    have hne : (⟨parR v, hr.parR_lt v hv⟩ : Fin n) ≠ u := by
      intro heq; rw [heq] at hvis; omega
    rw [Function.update_of_ne hne]
    exact hr.rank_parR v hv
  · intro x hx hmx hlt
    by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_self]
      have hv1' : visR ⟨mateL x, hlt⟩ = 1 := hv1
      exact ⟨hv1', hr.rankR_le _ hv1'⟩
    · simp only [Function.update_of_ne hxu] at hx ⊢
      exact hr.rank_mate x hx hmx hlt

private theorem wave_progress {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched mateL visL0 visR0 visL1 visR1 : Fin n → ℕ} {w : ℕ}
    (hR0_le : ∀ v, visR0 v ≤ 1) (hR1_le : ∀ v, visR1 v ≤ 1)
    (hL0_le : ∀ u, visL0 u ≤ 1) (hL1_le : ∀ u, visL1 u ≤ 1)
    (hRL0 : ReachClosedRL matched mateL visL0 visR0)
    (hProg0 : ReachDone G matched mateL visL0 visR0 ∨
      w ≤ (Finset.univ.filter (fun v : Fin n => visR0 v = 1)).card)
    (hR_mono : ∀ v, visR0 v = 1 → visR1 v = 1)
    (hR_new : ∀ v, visR1 v = 1 → visR0 v = 1 ∨ ∃ u : Fin n, visL0 u = 1 ∧ G.Adj u v)
    (hLR1 : ReachClosedLR G visL0 visR1)
    (hL_mono : ∀ u, visL0 u = 1 → visL1 u = 1)
    (hL_new : ∀ u, visL1 u = 1 → visL0 u = 1 ∨ (matched u = 1 ∧ ∃ hm : mateL u < n, visR1 ⟨mateL u, hm⟩ = 1))
    (hRL1 : ReachClosedRL matched mateL visL1 visR1) :
    ReachDone G matched mateL visL1 visR1 ∨
      w + 1 ≤ (Finset.univ.filter (fun v : Fin n => visR1 v = 1)).card := by
  by_cases hsame : ∀ v : Fin n, visR1 v = visR0 v
  · left
    have hL_same : ∀ u : Fin n, visL1 u = visL0 u := by
      intro u
      by_cases h1 : visL1 u = 1
      · rcases hL_new u h1 with h0 | ⟨hmu, hm, hv1⟩
        · omega
        · rw [hsame] at hv1
          have h0 := hRL0 u hmu hm hv1
          omega
      · have h1z : visL1 u = 0 := by have := hL1_le u; omega
        have h0z : visL0 u = 0 := by
          by_contra hne
          have h01 : visL0 u = 1 := by have := hL0_le u; omega
          have := hL_mono u h01; omega
        omega
    refine ⟨?_, hRL1⟩
    intro u v hu hadj
    rw [hL_same] at hu
    exact hLR1 u v hu hadj
  · push_neg at hsame
    obtain ⟨v0, hv0⟩ := hsame
    have hv0_0 : visR0 v0 = 0 := by
      by_contra hne
      have h01 : visR0 v0 = 1 := by have := hR0_le v0; omega
      exact hv0 (by rw [hR_mono v0 h01, h01])
    have hv0_1 : visR1 v0 = 1 := by have := hR1_le v0; omega
    rcases hProg0 with ⟨hLR0, _⟩ | hcard0
    · exfalso
      rcases hR_new v0 hv0_1 with h0 | ⟨u, hu, hadj⟩
      · omega
      · have := hLR0 u v0 hu hadj; omega
    · right
      have hsub : Finset.univ.filter (fun v : Fin n => visR0 v = 1) ⊂
          Finset.univ.filter (fun v : Fin n => visR1 v = 1) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v0, by simp [hv0_1], by simp [hv0_0]⟩
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hR_mono v hv
      have hlt := Finset.card_lt_card hsub
      omega

private theorem reachDone_of_waves_ge {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched mateL visL visR : Fin n → ℕ}
    (h : ReachDone G matched mateL visL visR ∨
      n + 1 ≤ (Finset.univ.filter (fun v : Fin n => visR v = 1)).card) :
    ReachDone G matched mateL visL visR := by
  rcases h with hdone | hcard
  · exact hdone
  · exfalso
    have hle : (Finset.univ.filter (fun v : Fin n => visR v = 1)).card ≤ n := by
      calc (Finset.univ.filter (fun v : Fin n => visR v = 1)).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    omega

/-! ### Single-Token Backtracking Augmentation -/

private structure AugInv {n : ℕ} (G : SimpleGraph (Fin n))
    (matched0 mateL0 visL visR parR rankL rankR matched mateL degR : Fin n → ℕ)
    (curV : Fin n) : Prop where
  matched_le : ∀ u, matched u ≤ 1
  mate_lt : ∀ u, mateL u < n
  mate_adj : ∀ u, matched u = 1 → G.Adj u ⟨mateL u, mate_lt u⟩
  deg_le : ∀ v, degR v ≤ 5
  deg_eq_other : ∀ v, v ≠ curV →
    degR v = (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = v.val)).card
  deg_eq_cur :
    degR curV = (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = curV.val)).card + 1
  curV_vis : visR curV = 1
  agree_below : ∀ u, visL u = 1 → rankL u < rankR curV →
    matched u = matched0 u ∧ mateL u = mateL0 u
  mcount_eq : matchCount matched = matchCount matched0

private theorem augInv_init {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched0 mateL0 degR0 visL visR parR rankL rankR : Fin n → ℕ}
    (hm : MatchingInv G matched0 mateL0 degR0)
    {vT : Fin n} (hvis : visR vT = 1) (hdeg_lt : degR0 vT < 5) :
    AugInv G matched0 mateL0 visL visR parR rankL rankR
      matched0 mateL0 (Function.update degR0 vT (degR0 vT + 1)) vT where
  matched_le := hm.matched_le
  mate_lt := hm.mate_lt
  mate_adj := hm.mate_adj
  deg_le := fun v => by
    by_cases hv : v = vT
    · subst hv; simp; omega
    · simp [Function.update_of_ne hv, hm.deg_le v]
  deg_eq_other := fun v hv => by
    simp [Function.update_of_ne hv, hm.deg_eq v]
  deg_eq_cur := by simp [hm.deg_eq vT]
  curV_vis := hvis
  agree_below := fun _ _ _ => ⟨rfl, rfl⟩
  mcount_eq := rfl

private theorem card_filter_update_matched_add {n : ℕ} (matched mateL : Fin n → ℕ)
    {curU curV : Fin n} (h0 : matched curU = 0) :
    (∀ v : Fin n, v ≠ curV →
      (Finset.univ.filter (fun u : Fin n =>
        Function.update matched curU 1 u = 1 ∧ Function.update mateL curU curV.val u = v.val)).card =
      (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = v.val)).card) ∧
    (Finset.univ.filter (fun u : Fin n =>
      Function.update matched curU 1 u = 1 ∧ Function.update mateL curU curV.val u = curV.val)).card =
    (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = curV.val)).card + 1 := by
  constructor
  · intro v hv
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u = curU
    · subst hu; simp [h0, Fin.val_ne_of_ne hv.symm]
    · simp [Function.update_of_ne hu]
  · have hset : Finset.univ.filter (fun u : Fin n =>
        Function.update matched curU 1 u = 1 ∧ Function.update mateL curU curV.val u = curV.val) =
        insert curU (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = curV.val)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hu : u = curU
      · subst hu; simp
      · simp [Function.update_of_ne hu, hu]
    rw [hset, Finset.card_insert_of_notMem]
    simp [h0]

private theorem card_filter_update_mate_switch {n : ℕ} (matched mateL : Fin n → ℕ)
    {curU curV nextV : Fin n} (h1 : matched curU = 1) (hmate : mateL curU = nextV.val)
    (hne : nextV ≠ curV) :
    (∀ v : Fin n, v ≠ curV → v ≠ nextV →
      (Finset.univ.filter (fun u : Fin n =>
        Function.update matched curU 1 u = 1 ∧ Function.update mateL curU curV.val u = v.val)).card =
      (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = v.val)).card) ∧
    (Finset.univ.filter (fun u : Fin n =>
      Function.update matched curU 1 u = 1 ∧ Function.update mateL curU curV.val u = curV.val)).card =
    (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = curV.val)).card + 1 ∧
    (Finset.univ.filter (fun u : Fin n =>
      Function.update matched curU 1 u = 1 ∧ Function.update mateL curU curV.val u = nextV.val)).card + 1 =
    (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = nextV.val)).card := by
  have hup_m : Function.update matched curU 1 = matched := by
    funext u; by_cases hu : u = curU
    · subst hu; simp [h1]
    · simp [Function.update_of_ne hu]
  rw [hup_m]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv1 hv2
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u = curU
    · subst hu
      simp [h1, hmate, Fin.val_ne_of_ne hv1.symm, Fin.val_ne_of_ne hv2.symm]
    · simp [Function.update_of_ne hu]
  · have hset : Finset.univ.filter (fun u : Fin n =>
        matched u = 1 ∧ Function.update mateL curU curV.val u = curV.val) =
        insert curU (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = curV.val)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hu : u = curU
      · subst hu; simp [h1]
      · simp [Function.update_of_ne hu, hu]
    rw [hset, Finset.card_insert_of_notMem]
    simp [h1, hmate, Fin.val_ne_of_ne hne]
  · have hset : Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = nextV.val) =
        insert curU (Finset.univ.filter (fun u : Fin n =>
          matched u = 1 ∧ Function.update mateL curU curV.val u = nextV.val)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hu : u = curU
      · subst hu; simp [h1, hmate]
      · simp [Function.update_of_ne hu, hu]
    rw [hset, Finset.card_insert_of_notMem]
    simp [Fin.val_ne_of_ne hne.symm]

private theorem augInv_step_finish {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched0 mateL0 visL visR parR rankL rankR matched mateL degR : Fin n → ℕ} {w : ℕ}
    {curV : Fin n}
    (hr : ReachRanks G matched0 mateL0 visL visR parR rankL rankR w w)
    (ha : AugInv G matched0 mateL0 visL visR parR rankL rankR matched mateL degR curV)
    (curU : Fin n) (hcurU : curU.val = parR curV) (h0 : matched curU = 0) :
    MatchingInv G (Function.update matched curU 1) (Function.update mateL curU curV.val) degR ∧
    matchCount (Function.update matched curU 1) = matchCount matched0 + 1 := by
  have hcurU_eq : curU = ⟨parR curV, hr.parR_lt curV ha.curV_vis⟩ := Fin.ext hcurU
  have hadj : G.Adj curU curV := by
    rw [hcurU_eq]; exact (hr.parR_spec curV ha.curV_vis).2
  have hmate_lt' : ∀ u, Function.update mateL curU curV.val u < n := by
    intro u; by_cases hu : u = curU
    · subst hu; simp [curV.isLt]
    · simp [Function.update_of_ne hu, ha.mate_lt u]
  have hcards := card_filter_update_matched_add matched mateL (curV := curV) h0
  refine ⟨⟨?_, hmate_lt', ?_, ?_, ha.deg_le⟩, ?_⟩
  · intro u; by_cases hu : u = curU
    · subst hu; simp
    · simp [Function.update_of_ne hu, ha.matched_le u]
  · intro u hu1
    by_cases hu : u = curU
    · subst hu
      have heq : (⟨Function.update mateL u curV.val u, hmate_lt' u⟩ : Fin n) = curV := by
        apply Fin.ext; simp
      rw [heq]; exact hadj
    · have hu1' : matched u = 1 := by simpa [Function.update_of_ne hu] using hu1
      have heq : (⟨Function.update mateL curU curV.val u, hmate_lt' u⟩ : Fin n) =
          ⟨mateL u, ha.mate_lt u⟩ := by
        apply Fin.ext; simp [Function.update_of_ne hu]
      rw [heq]; exact ha.mate_adj u hu1'
  · intro v
    by_cases hv : v = curV
    · subst hv; rw [ha.deg_eq_cur, hcards.2]
    · rw [ha.deg_eq_other v hv, hcards.1 v hv]
  · show (Finset.univ.filter (fun u : Fin n => Function.update matched curU 1 u = 1)).card =
      matchCount matched0 + 1
    have hset : Finset.univ.filter (fun u : Fin n => Function.update matched curU 1 u = 1) =
        insert curU (Finset.univ.filter (fun u : Fin n => matched u = 1)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hu : u = curU
      · subst hu; simp
      · simp [hu]
    rw [hset, Finset.card_insert_of_notMem (by simp [h0]), ← matchCount, ha.mcount_eq]

private theorem augInv_step_continue {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched0 mateL0 visL visR parR rankL rankR matched mateL degR : Fin n → ℕ} {w : ℕ}
    {curV : Fin n}
    (hr : ReachRanks G matched0 mateL0 visL visR parR rankL rankR w w)
    (ha : AugInv G matched0 mateL0 visL visR parR rankL rankR matched mateL degR curV)
    (curU : Fin n) (hcurU : curU.val = parR curV) (h1 : matched curU = 1) :
    let nextV : Fin n := ⟨mateL curU, ha.mate_lt curU⟩
    AugInv G matched0 mateL0 visL visR parR rankL rankR
      (Function.update matched curU 1) (Function.update mateL curU curV.val) degR nextV ∧
    rankR nextV < rankR curV := by
  intro nextV
  have hcurU_eq : curU = ⟨parR curV, hr.parR_lt curV ha.curV_vis⟩ := Fin.ext hcurU
  have hcurU_vis : visL curU = 1 := by
    rw [hcurU_eq]; exact (hr.parR_spec curV ha.curV_vis).1
  have hadj : G.Adj curU curV := by
    rw [hcurU_eq]; exact (hr.parR_spec curV ha.curV_vis).2
  have hrank_lt : rankL curU < rankR curV := by
    rw [hcurU_eq]; exact hr.rank_parR curV ha.curV_vis
  have ⟨hagree_m, hagree_mate⟩ := ha.agree_below curU hcurU_vis hrank_lt
  have h0m : matched0 curU = 1 := by omega
  have hlt0 : mateL0 curU < n := by rw [← hagree_mate]; exact ha.mate_lt curU
  have hnextV_eq : nextV = ⟨mateL0 curU, hlt0⟩ := Fin.ext hagree_mate
  have ⟨hnext_vis, hnext_rank_le⟩ := hr.rank_mate curU hcurU_vis h0m hlt0
  rw [← hnextV_eq] at hnext_vis hnext_rank_le
  have hrank_next_lt : rankR nextV < rankR curV := lt_of_le_of_lt hnext_rank_le hrank_lt
  have hne : nextV ≠ curV := by
    intro heq; rw [heq] at hrank_next_lt; exact Nat.lt_irrefl _ hrank_next_lt
  have hmate_lt' : ∀ u, Function.update mateL curU curV.val u < n := by
    intro u; by_cases hu : u = curU
    · subst hu; simp [curV.isLt]
    · simp [Function.update_of_ne hu, ha.mate_lt u]
  have hcards := card_filter_update_mate_switch matched mateL h1 (rfl : mateL curU = nextV.val) hne
  have hup_m : Function.update matched curU 1 = matched := by
    funext u; by_cases hu : u = curU
    · subst hu; simp [h1]
    · simp [Function.update_of_ne hu]
  refine ⟨⟨?_, hmate_lt', ?_, ha.deg_le, ?_, ?_, hnext_vis, ?_, ?_⟩, hrank_next_lt⟩
  · rw [hup_m]; exact ha.matched_le
  · intro u hu1
    by_cases hu : u = curU
    · subst hu
      have heq : (⟨Function.update mateL u curV.val u, hmate_lt' u⟩ : Fin n) = curV := by
        apply Fin.ext; simp
      rw [heq]; exact hadj
    · have hu1' : matched u = 1 := by simpa [Function.update_of_ne hu] using hu1
      have heq : (⟨Function.update mateL curU curV.val u, hmate_lt' u⟩ : Fin n) =
          ⟨mateL u, ha.mate_lt u⟩ := by
        apply Fin.ext; simp [Function.update_of_ne hu]
      rw [heq]; exact ha.mate_adj u hu1'
  · intro v hv_ne
    by_cases hv_cur : v = curV
    · subst hv_cur; rw [ha.deg_eq_cur, hcards.2.1]
    · rw [ha.deg_eq_other v hv_cur, hcards.1 v hv_cur hv_ne]
  · rw [ha.deg_eq_other nextV hne, ← hcards.2.2]
  · intro u hu_vis hu_rank
    have hu_ne : u ≠ curU := by
      intro heq; subst heq; omega
    simp only [Function.update_of_ne hu_ne]
    exact ha.agree_below u hu_vis (lt_trans hu_rank hrank_next_lt)
  · rw [hup_m]; exact ha.mcount_eq

/-! ### Flow-Decomposition Duality (`IsFlowDecomposition`) -/

private theorem flowDecomposition_of_no_augment {n : ℕ} {G : SimpleGraph (Fin n)}
    {matched mateL degR visL visR parR rankL rankR : Fin n → ℕ} {w : ℕ}
    (hm : MatchingInv G matched mateL degR)
    (hr : ReachRanks G matched mateL visL visR parR rankL rankR w w)
    (hdone : ReachDone G matched mateL visL visR)
    (hsat : ∀ v : Fin n, visR v = 1 → degR v = 5) :
    let B : Finset (Fin n) := Finset.univ.filter (fun u => visL u = 1)
    let R : Finset (Fin n) := Finset.univ.filter (fun v => visR v = 1)
    let C : Finset (Fin n) := Finset.univ.filter (fun u => visL u = 0 ∧ visR u = 0)
    let f : Fin n → Fin n := fun u => ⟨mateL u, hm.mate_lt u⟩
    IsFlowDecomposition G B R C f ∧ (∀ u : Fin n, visL u + visR u ≤ 1) := by
  intro B R C f
  let U0 : Finset (Fin n) := Finset.univ.filter (fun u => matched u = 0)
  let M_in : Finset (Fin n) → Finset (Fin n) := fun S => S.filter (fun u => matched u = 1)
  -- Step 1: Upper bound |A'| ≤ |U0| + 5|D'| for any valid pair (A', D') with N_G(A') ⊆ D'.
  have hupper : ∀ (A' D' : Finset (Fin n)),
      (∀ u ∈ A', ∀ v : Fin n, G.Adj u v → v ∈ D') → A'.card ≤ U0.card + 5 * D'.card := by
    intro A' D' hclosed
    have hsplit : A'.card = (A'.filter (fun u => matched u = 0)).card + (M_in A').card := by
      have hdisj : Disjoint (A'.filter (fun u => matched u = 0)) (M_in A') := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter, M_in] at hu1 hu2
        omega
      have hunion : A'.filter (fun u => matched u = 0) ∪ M_in A' = A' := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, M_in]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; have := hm.matched_le u
          by_cases h0 : matched u = 0
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h1 : (A'.filter (fun u => matched u = 0)).card ≤ U0.card :=
      Finset.card_le_card (fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U0] at hu ⊢; exact hu.2)
    have h2 : (M_in A').card ≤ 5 * D'.card := by
      have hmaps : ∀ u ∈ M_in A', f u ∈ D' := by
        intro u hu
        simp only [Finset.mem_filter, M_in] at hu
        exact hclosed u hu.1 (f u) (hm.mate_adj u hu.2)
      have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
      calc (M_in A').card
          = ∑ v ∈ D', (Finset.filter (fun u => f u = v) (M_in A')).card := hfiber
        _ ≤ ∑ v ∈ D', degR v := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [hm.deg_eq v]
            refine Finset.card_le_card fun u hu => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, M_in] at hu ⊢
            exact ⟨hu.1.2, congrArg Fin.val hu.2⟩
        _ ≤ ∑ _v ∈ D', 5 := Finset.sum_le_sum fun v _ => hm.deg_le v
        _ = 5 * D'.card := by simp [Nat.mul_comm]
    omega
  -- Step 2: Exact equality |B| = |U0| + 5|R| for (B, R).
  have hexact : B.card = U0.card + 5 * R.card := by
    have hdisj : Disjoint U0 (M_in B) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, U0, M_in] at hu1 hu2
      omega
    have hunion : U0 ∪ M_in B = B := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, U0, M_in, B]
      constructor
      · rintro (h0 | ⟨hB, _⟩)
        · exact hr.unmatched_vis u h0
        · exact hB
      · intro hB; have := hm.matched_le u; omega
    have hsplit : B.card = U0.card + (M_in B).card :=
      calc B.card = (U0 ∪ M_in B).card := by rw [hunion]
        _ = U0.card + (M_in B).card := Finset.card_union_of_disjoint hdisj
    have hmaps : ∀ u ∈ M_in B, f u ∈ R := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M_in, B, R] at hu ⊢
      exact hdone.1 u (f u) hu.1 (hm.mate_adj u hu.2)
    have hMB : (M_in B).card = 5 * R.card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hterm : ∀ v ∈ R, (Finset.filter (fun u => f u = v) (M_in B)).card = 5 := by
        intro v hv
        have hv1 : visR v = 1 := by simpa [R] using hv
        rw [← hsat v hv1, hm.deg_eq v]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, M_in, B]
        constructor
        · rintro ⟨⟨_, hm1⟩, hfv⟩
          exact ⟨hm1, congrArg Fin.val hfv⟩
        · rintro ⟨hm1, hmate⟩
          have hfv : f u = v := Fin.ext hmate
          have hv_eq : (⟨mateL u, hm.mate_lt u⟩ : Fin n) = v := hfv
          have huB : visL u = 1 := hdone.2 u hm1 (hm.mate_lt u) (by rw [hv_eq]; exact hv1)
          exact ⟨⟨huB, hm1⟩, hfv⟩
      rw [Finset.sum_congr rfl hterm]
      simp [Nat.mul_comm]
    omega
  -- Step 3: Deduce B ∩ R = ∅ using optimality on (B \ R, R \ B).
  have hdisj_BR : Disjoint B R := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hpos : 0 < (B ∩ R).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hcl_sub : ∀ u ∈ B \ R, ∀ v : Fin n, G.Adj u v → v ∈ R \ B := by
      intro u hu v hadj
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, B, R] at hu ⊢
      refine ⟨hdone.1 u v hu.1 hadj, ?_⟩
      intro hv1
      exact hu.2 (hdone.1 v u hv1 hadj.symm)
    have hopt := hupper (B \ R) (R \ B) hcl_sub
    have hB_eq : (B \ R).card + (B ∩ R).card = B.card := Finset.card_sdiff_add_card_inter B R
    have hR_eq : (R \ B).card + (R ∩ B).card = R.card := Finset.card_sdiff_add_card_inter R B
    rw [Finset.inter_comm] at hR_eq
    omega
  -- Step 4: Deduce R = graphNeighbors G B using optimality on (B, graphNeighbors G B).
  have hR_eq_N : R = graphNeighbors G B := by
    have hsub : graphNeighbors G B ⊆ R := by
      intro v hv
      classical
      simp only [graphNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, B, R] at hv ⊢
      obtain ⟨b, hb, hadj⟩ := hv
      exact hdone.1 b v hb hadj
    have hopt := hupper B (graphNeighbors G B) (fun u hu v hadj => by
      classical
      simp only [graphNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hu, hadj⟩)
    have hcard_le : R.card ≤ (graphNeighbors G B).card := by omega
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  -- Step 5: Assemble IsFlowDecomposition G B R C f and visL u + visR u ≤ 1.
  have hsum_le : ∀ u : Fin n, visL u + visR u ≤ 1 := by
    intro u
    have hL := hr.visL_le u; have hR := hr.visR_le u
    by_contra hgt
    have huB : u ∈ B := by simp [B]; omega
    have huR : u ∈ R := by simp [R]; omega
    exact Finset.disjoint_left.mp hdisj_BR huB huR
  refine ⟨⟨hdisj_BR, ?_, ?_, ?_, ?_, hR_eq_N, by omega, ?_⟩, hsum_le⟩
  · rw [Finset.disjoint_left]
    intro u huB huC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, C] at huB huC
    omega
  · rw [Finset.disjoint_left]
    intro u huR huC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, C] at huR huC
    omega
  · ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B, R, C, iff_true]
    have := hr.visL_le u; have := hr.visR_le u; omega
  · intro u hu v hv hadj
    have hvR : v ∈ R := by
      rw [hR_eq_N]; classical
      simp only [graphNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hu, hadj⟩
    exact Finset.disjoint_left.mp hdisj_BR hv hvR
  · -- IsStarMap G C f
    refine ⟨?_, ?_⟩
    · intro u huC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at huC
      have hmu : matched u = 1 := by
        have := hm.matched_le u
        by_contra hne
        have h0 : matched u = 0 := by omega
        have := hr.unmatched_vis u h0; omega
      have hadj : G.Adj u (f u) := hm.mate_adj u hmu
      have hfu_notR : visR (f u) = 0 := by
        have := hr.visR_le (f u)
        by_contra hne
        have hv1 : visR (f u) = 1 := by omega
        have := hdone.2 u hmu (hm.mate_lt u) hv1
        omega
      have hfu_notB : visL (f u) = 0 := by
        have := hr.visL_le (f u)
        by_contra hne
        have hB1 : visL (f u) = 1 := by omega
        have := hdone.1 (f u) u hB1 hadj.symm
        omega
      refine ⟨?_, hadj, (G.ne_of_adj hadj).symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C]
      exact ⟨hfu_notB, hfu_notR⟩
    · intro v _
      calc (C.filter (fun u => f u = v)).card
          ≤ (Finset.univ.filter (fun u : Fin n => matched u = 1 ∧ mateL u = v.val)).card := by
            refine Finset.card_le_card fun u hu => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hu ⊢
            have hmu : matched u = 1 := by
              have := hm.matched_le u
              by_contra hne
              have := hr.unmatched_vis u (by omega); omega
            exact ⟨hmu, congrArg Fin.val hu.2⟩
        _ = degR v := (hm.deg_eq v).symm
        _ ≤ 5 := hm.deg_le v

/-! ## Layer D: RAM Program (`lemma6Prog`) and Execution Proofs -/

local notation "rN" => (0 : ℕ)
local notation "rZ" => (1 : ℕ)
local notation "rOne" => (2 : ℕ)
local notation "rFive" => (3 : ℕ)
local notation "rBaseAdj" => (4 : ℕ)
local notation "rBaseVisL" => (5 : ℕ)
local notation "rBaseVisR" => (6 : ℕ)
local notation "rBaseC" => (7 : ℕ)
local notation "rBaseMate" => (8 : ℕ)
local notation "rBaseMatch" => (9 : ℕ)
local notation "rBaseDegR" => (10 : ℕ)
local notation "rBaseParR" => (11 : ℕ)
local notation "rOuter" => (12 : ℕ)
local notation "rWave" => (13 : ℕ)
local notation "rU" => (14 : ℕ)
local notation "rRemU" => (15 : ℕ)
local notation "rV" => (16 : ℕ)
local notation "rRemV" => (17 : ℕ)
local notation "rRowPtr" => (18 : ℕ)
local notation "rFound" => (19 : ℕ)
local notation "rTarget" => (20 : ℕ)
local notation "rCurU" => (21 : ℕ)
local notation "rOldM" => (22 : ℕ)
local notation "rNextV" => (23 : ℕ)
local notation "rPtr" => (24 : ℕ)
local notation "rVal" => (25 : ℕ)
local notation "rTmp" => (26 : ℕ)
local notation "rTmp2" => (27 : ℕ)

/-! ### Program Statements -/

private def packBitsStmt : Stmt :=
  seqList [
    .op (.add 2 2 3), .op (.add 2 2 2),
    .op (.add 2 2 4), .op (.add 2 2 2),
    .op (.add 2 2 5), .op (.add 2 2 2),
    .op (.add 2 2 6)
  ]

private def mulNNStmt : Stmt :=
  seqList [
    .op (.const 3 1),
    .op (.add 4 0 1),
    .op (.const 5 0),
    .whileNZ 4 (seqList [.op (.add 5 5 0), .op (.sub 4 4 3)])
  ]

private def unpackBitStmt (thresh subVal off : ℕ) : Stmt :=
  seqList [
    .op (.const 4 thresh),
    .op (.sub 4 2 4),
    .ifz 4 .nop (seqList [
      .op (.const 4 subVal),
      .op (.sub 2 2 4),
      .op (.const 4 off),
      .op (.add 4 6 4),
      .op (.store 4 3)
    ])
  ]

private def unpackBitsStmt : Stmt :=
  seqList [
    .op (.const 6 60),
    .op (.add 6 6 5),
    unpackBitStmt 7 8 1,
    unpackBitStmt 3 4 2,
    unpackBitStmt 1 2 3,
    .ifz 2 .nop (seqList [.op (.const 4 4), .op (.add 4 6 4), .op (.store 4 3)])
  ]

private def copyRestAdjStmt : Stmt :=
  seqList [
    .op (.const 4 7),
    .op (.const 2 5),
    .op (.add 2 6 2),
    .op (.const 6 5),
    .op (.sub 5 5 6),
    .whileNZ 5 (seqList [
      .op (.load 6 4),
      .op (.store 2 6),
      .op (.add 4 4 3),
      .op (.add 2 2 3),
      .op (.sub 5 5 3)
    ])
  ]

private def initRegsStmt : Stmt :=
  seqList [
    .op (.sub 4 2 4),
    .op (.const 2 2),
    .op (.add 4 4 2),
    .op (.const rOne 1),
    .op (.const rFive 5),
    .op (.add rBaseVisL rBaseAdj rBaseAdj),
    .op (.const rTmp 50),
    .op (.sub rBaseVisL rBaseVisL rTmp),
    .op (.add rBaseVisR rBaseVisL rN),
    .op (.add rBaseC rBaseVisR rN),
    .op (.add rBaseMate rBaseC rN),
    .op (.add rBaseMatch rBaseMate rN),
    .op (.add rBaseDegR rBaseMatch rN),
    .op (.add rBaseParR rBaseDegR rN)
  ]

private def relocateStmt : Stmt :=
  seqList [packBitsStmt, mulNNStmt, unpackBitsStmt, copyRestAdjStmt, initRegsStmt]

private def resetVisStmt : Stmt :=
  seqList [
    .op (.const rU 0),
    .op (.add rRemU rN rZ),
    .whileNZ rRemU (seqList [
      .op (.add rPtr rBaseMatch rU),
      .op (.load rVal rPtr),
      .op (.sub rTmp rOne rVal),
      .op (.add rPtr rBaseVisL rU),
      .op (.store rPtr rTmp),
      .op (.add rPtr rBaseVisR rU),
      .op (.store rPtr rZ),
      .op (.add rU rU rOne),
      .op (.sub rRemU rRemU rOne)
    ])
  ]

private def waveLRInnerCheckStmt : Stmt :=
  seqList [
    .op (.add rPtr rRowPtr rV),
    .op (.load rVal rPtr),
    .ifz rVal .nop (seqList [
      .op (.add rPtr rBaseVisR rV),
      .op (.load rVal rPtr),
      .ifz rVal (seqList [
        .op (.store rPtr rOne),
        .op (.add rPtr rBaseParR rV),
        .op (.store rPtr rU)
      ]) .nop
    ])
  ]

private def waveLRInnerStmt : Stmt :=
  seqList [
    .op (.const rV 0),
    .op (.add rRemV rN rZ),
    .whileNZ rRemV (seqList [
      waveLRInnerCheckStmt,
      .op (.add rV rV rOne),
      .op (.sub rRemV rRemV rOne)
    ])
  ]

private def waveLRStmt : Stmt :=
  seqList [
    .op (.const rU 0),
    .op (.add rRemU rN rZ),
    .op (.add rRowPtr rBaseAdj rZ),
    .whileNZ rRemU (seqList [
      .op (.add rPtr rBaseVisL rU),
      .op (.load rVal rPtr),
      .ifz rVal .nop waveLRInnerStmt,
      .op (.add rRowPtr rRowPtr rN),
      .op (.add rU rU rOne),
      .op (.sub rRemU rRemU rOne)
    ])
  ]

private def waveRLCheckStmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseVisL rU),
    .op (.load rVal rPtr),
    .ifz rVal (seqList [
      .op (.add rPtr rBaseMatch rU),
      .op (.load rVal rPtr),
      .ifz rVal .nop (seqList [
        .op (.add rPtr rBaseMate rU),
        .op (.load rV rPtr),
        .op (.add rPtr rBaseVisR rV),
        .op (.load rVal rPtr),
        .ifz rVal .nop (seqList [
          .op (.add rPtr rBaseVisL rU),
          .op (.store rPtr rOne)
        ])
      ])
    ]) .nop
  ]

private def waveRLStmt : Stmt :=
  seqList [
    .op (.const rU 0),
    .op (.add rRemU rN rZ),
    .whileNZ rRemU (seqList [
      waveRLCheckStmt,
      .op (.add rU rU rOne),
      .op (.sub rRemU rRemU rOne)
    ])
  ]

private def bfsWavesStmt : Stmt :=
  seqList [
    resetVisStmt,
    .op (.add rWave rN rOne),
    .whileNZ rWave (seqList [
      waveLRStmt,
      waveRLStmt,
      .op (.sub rWave rWave rOne)
    ])
  ]

private def findTargetCheckStmt : Stmt :=
  .ifz rFound (seqList [
    .op (.add rPtr rBaseVisR rV),
    .op (.load rVal rPtr),
    .ifz rVal .nop (seqList [
      .op (.add rPtr rBaseDegR rV),
      .op (.load rVal rPtr),
      .op (.sub rTmp rFive rVal),
      .ifz rTmp .nop (seqList [
        .op (.const rFound 1),
        .op (.add rTarget rV rZ)
      ])
    ])
  ]) .nop

private def findTargetStmt : Stmt :=
  seqList [
    .op (.const rFound 0),
    .op (.const rV 0),
    .op (.add rRemV rN rZ),
    .whileNZ rRemV (seqList [
      findTargetCheckStmt,
      .op (.add rV rV rOne),
      .op (.sub rRemV rRemV rOne)
    ])
  ]

private def augmentStepStmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseParR rTarget),
    .op (.load rCurU rPtr),
    .op (.add rPtr rBaseMatch rCurU),
    .op (.load rOldM rPtr),
    .op (.add rPtr rBaseMate rCurU),
    .op (.load rNextV rPtr),
    .op (.add rPtr rBaseMatch rCurU),
    .op (.store rPtr rOne),
    .op (.add rPtr rBaseMate rCurU),
    .op (.store rPtr rTarget),
    .ifz rOldM (.op (.const rFound 0)) (.op (.add rTarget rNextV rZ))
  ]

private def augmentStmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseDegR rTarget),
    .op (.load rVal rPtr),
    .op (.add rVal rVal rOne),
    .op (.store rPtr rVal),
    .op (.const rFound 1),
    .whileNZ rFound augmentStepStmt
  ]

private def mainLoopStmt : Stmt :=
  seqList [
    .op (.const rOuter 1),
    .whileNZ rOuter (seqList [
      bfsWavesStmt,
      findTargetStmt,
      .ifz rFound (.op (.const rOuter 0)) augmentStmt
    ])
  ]

private def fillCStmt : Stmt :=
  seqList [
    .op (.const rU 0),
    .op (.add rRemU rN rZ),
    .whileNZ rRemU (seqList [
      .op (.add rPtr rBaseVisL rU),
      .op (.load rVal rPtr),
      .op (.sub rTmp rOne rVal),
      .op (.add rPtr rBaseVisR rU),
      .op (.load rVal rPtr),
      .op (.sub rTmp rTmp rVal),
      .op (.add rPtr rBaseC rU),
      .op (.store rPtr rTmp),
      .op (.add rU rU rOne),
      .op (.sub rRemU rRemU rOne)
    ])
  ]

private def copyDownStmt : ℕ → Stmt
  | 0 => .nop
  | 1 => .nop
  | k + 1 =>
    .seq (.op (.load (k + 1) 1)) (.seq (.op (.sub 1 1 0)) (copyDownStmt k))

private def copyOutput4nStmt : Stmt :=
  seqList [
    .op (.add rTmp rN rN),
    .op (.add rTmp rTmp rTmp),
    .op (.const rU 28),
    .op (.sub rRemU rTmp rU),
    .whileNZ rRemU (seqList [
      .op (.add rPtr rBaseVisL rU),
      .op (.load rVal rPtr),
      .op (.store rU rVal),
      .op (.add rU rU rOne),
      .op (.sub rRemU rRemU rOne)
    ]),
    .op (.const rTmp 27),
    .op (.add 1 rBaseVisL rTmp),
    .op (.const 0 1),
    copyDownStmt 27,
    .op (.sub 0 1 0),
    .op (.load 0 0),
    .op (.load 1 1)
  ]

private def bodyStmt : Stmt :=
  seqList [relocateStmt, mainLoopStmt, fillCStmt, copyOutput4nStmt]

private def lemma6Prog : List Instr :=
  [.jz rN (1 + (bodyStmt.compile rZ 1).length)] ++ bodyStmt.compile rZ 1 ++ [.halt]

/-! ### Machine Base Invariant and Array Accessors -/

private def baseAdj (n : ℕ) : ℕ := 60 + n * n
private def baseWork (n : ℕ) : ℕ := 70 + 2 * n * n

private def memVisL (n : ℕ) (m : ℕ → ℕ) : Fin n → ℕ := fun u => m (baseWork n + u.val)
private def memVisR (n : ℕ) (m : ℕ → ℕ) : Fin n → ℕ := fun u => m (baseWork n + n + u.val)
private def memArrC (n : ℕ) (m : ℕ → ℕ) : Fin n → ℕ := fun u => m (baseWork n + 2 * n + u.val)
private def memMate (n : ℕ) (m : ℕ → ℕ) : Fin n → ℕ := fun u => m (baseWork n + 3 * n + u.val)
private def memMatch (n : ℕ) (m : ℕ → ℕ) : Fin n → ℕ := fun u => m (baseWork n + 4 * n + u.val)
private def memDegR (n : ℕ) (m : ℕ → ℕ) : Fin n → ℕ := fun u => m (baseWork n + 5 * n + u.val)
private def memParR (n : ℕ) (m : ℕ → ℕ) : Fin n → ℕ := fun u => m (baseWork n + 6 * n + u.val)

private structure BaseInv (n : ℕ) (G : SimpleGraph (Fin n)) (m : ℕ → ℕ) : Prop where
  hn : 1 ≤ n
  reg_N : m rN = n
  reg_Z : m rZ = 0
  reg_One : m rOne = 1
  reg_Five : m rFive = 5
  reg_BaseAdj : m rBaseAdj = baseAdj n
  reg_BaseVisL : m rBaseVisL = baseWork n
  reg_BaseVisR : m rBaseVisR = baseWork n + n
  reg_BaseC : m rBaseC = baseWork n + 2 * n
  reg_BaseMate : m rBaseMate = baseWork n + 3 * n
  reg_BaseMatch : m rBaseMatch = baseWork n + 4 * n
  reg_BaseDegR : m rBaseDegR = baseWork n + 5 * n
  reg_BaseParR : m rBaseParR = baseWork n + 6 * n
  arr_Adj : ∀ u v : Fin n,
    m (baseAdj n + u.val * n + v.val) = @ite ℕ (G.Adj u v) (Classical.propDecidable _) 1 0

private theorem baseInv_update {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ → ℕ}
    (h : BaseInv n G m) {a val : ℕ}
    (ha : (12 ≤ a ∧ a < baseAdj n) ∨ baseWork n ≤ a) :
    BaseInv n G (Function.update m a val) := by
  have hne_lo : ∀ r < 12, r ≠ a := fun r hr => by
    rcases ha with ⟨h1, _⟩ | h2
    · omega
    · unfold baseWork at h2; omega
  have hne_adj : ∀ u v : Fin n, baseAdj n + u.val * n + v.val ≠ a := fun u v => by
    have hlt : u.val * n + v.val < n * n := by
      have hu := u.isLt; have hv := v.isLt
      calc u.val * n + v.val < u.val * n + n := by omega
        _ = (u.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rcases ha with ⟨_, h2⟩ | h2
    · omega
    · unfold baseAdj baseWork at *
      have : 2 * n * n = n * n + n * n := by ring
      omega
  refine ⟨h.hn,
    by rw [Function.update_of_ne (hne_lo 0 (by omega))]; exact h.reg_N,
    by rw [Function.update_of_ne (hne_lo 1 (by omega))]; exact h.reg_Z,
    by rw [Function.update_of_ne (hne_lo 2 (by omega))]; exact h.reg_One,
    by rw [Function.update_of_ne (hne_lo 3 (by omega))]; exact h.reg_Five,
    by rw [Function.update_of_ne (hne_lo 4 (by omega))]; exact h.reg_BaseAdj,
    by rw [Function.update_of_ne (hne_lo 5 (by omega))]; exact h.reg_BaseVisL,
    by rw [Function.update_of_ne (hne_lo 6 (by omega))]; exact h.reg_BaseVisR,
    by rw [Function.update_of_ne (hne_lo 7 (by omega))]; exact h.reg_BaseC,
    by rw [Function.update_of_ne (hne_lo 8 (by omega))]; exact h.reg_BaseMate,
    by rw [Function.update_of_ne (hne_lo 9 (by omega))]; exact h.reg_BaseMatch,
    by rw [Function.update_of_ne (hne_lo 10 (by omega))]; exact h.reg_BaseDegR,
    by rw [Function.update_of_ne (hne_lo 11 (by omega))]; exact h.reg_BaseParR,
    fun u v => by rw [Function.update_of_ne (hne_adj u v)]; exact h.arr_Adj u v⟩

private theorem baseInv_update_scratch {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ → ℕ}
    (h : BaseInv n G m) {r val : ℕ} (hr1 : 12 ≤ r) (hr2 : r < 60) :
    BaseInv n G (Function.update m r val) :=
  baseInv_update h (Or.inl ⟨hr1, by unfold baseAdj; omega⟩)

private theorem mem_slice_update_self {n : ℕ} (base : ℕ) (m : ℕ → ℕ) (u : Fin n) (val : ℕ) :
    (fun x : Fin n => Function.update m (base + u.val) val (base + x.val)) =
      Function.update (fun x : Fin n => m (base + x.val)) u val := by
  funext x
  by_cases hxu : x = u
  · subst hxu; simp
  · have hne : base + x.val ≠ base + u.val := by
      have := Fin.val_ne_of_ne hxu; omega
    simp [Function.update_of_ne hne, Function.update_of_ne hxu]

private theorem mem_slice_update_other {n : ℕ} (base : ℕ) (m : ℕ → ℕ) {a val : ℕ}
    (ha : a < base ∨ base + n ≤ a) :
    (fun x : Fin n => Function.update m a val (base + x.val)) =
      (fun x : Fin n => m (base + x.val)) := by
  funext x
  have hx := x.isLt
  have hne : base + x.val ≠ a := by omega
  simp [Function.update_of_ne hne]

/-! #### 1. Relocation & Initialization (`relocateStmt`) -/

private theorem exec_packBits {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hc : HasCodeAt P base (packBitsStmt.compile rZ base)) :
    let m0 := inputMem (encodeGraph G)
    let packed := 8 * m0 3 + 4 * m0 4 + 2 * m0 5 + m0 6
    ∃ m1, Exec P rZ base packBitsStmt m0 m1 7 ∧
      m1 2 = packed ∧ ∀ a, a ≠ 2 → m1 a = m0 a := by
  intro m0 packed
  have h2 : m0 2 = 0 := encodeGraph_get2 G hn
  unfold packBitsStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have r3 := hasCodeAt_seq_right r2
  have c4 := hasCodeAt_seq_left r3; have r4 := hasCodeAt_seq_right r3
  have c5 := hasCodeAt_seq_left r4; have r5 := hasCodeAt_seq_right r4
  have c6 := hasCodeAt_seq_left r5; have c7 := hasCodeAt_seq_right r5
  let m1 := Function.update m0 2 (m0 3)
  have e1 : Exec P rZ _ _ m0 m1 1 := exec_add_val c1 m0 (by rw [h2]; omega)
  let m2 := Function.update m1 2 (2 * m0 3)
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1]; omega)
  let m3 := Function.update m2 2 (2 * m0 3 + m0 4)
  have e3 : Exec P rZ _ _ m2 m3 1 := exec_add_val c3 m2 (by simp [m2, m1])
  let m4 := Function.update m3 2 (4 * m0 3 + 2 * m0 4)
  have e4 : Exec P rZ _ _ m3 m4 1 := exec_add_val c4 m3 (by simp [m3]; omega)
  let m5 := Function.update m4 2 (4 * m0 3 + 2 * m0 4 + m0 5)
  have e5 : Exec P rZ _ _ m4 m5 1 := exec_add_val c5 m4 (by simp [m4, m3, m2, m1])
  let m6 := Function.update m5 2 (8 * m0 3 + 4 * m0 4 + 2 * m0 5)
  have e6 : Exec P rZ _ _ m5 m6 1 := exec_add_val c6 m5 (by simp [m5]; omega)
  let m7 := Function.update m6 2 packed
  have e7 : Exec P rZ _ _ m6 m7 1 := exec_add_val c7 m6 (by simp [m6, m5, m4, m3, m2, m1, packed])
  refine ⟨m7, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5 (exec_seq e6 e7))))),
    by simp [m7], fun a ha => by
      simp [m7, m6, m5, m4, m3, m2, m1, Function.update_of_ne ha]⟩

private theorem exec_mulNN {P : List Instr} {base n : ℕ}
    (hc : HasCodeAt P base (mulNNStmt.compile rZ base))
    {m : ℕ → ℕ} (h0 : m 0 = n) (h1 : m 1 = 0) :
    ∃ m' t, Exec P rZ base mulNNStmt m m' t ∧ t ≤ 4 * n + 5 ∧
      m' 0 = n ∧ m' 1 = 0 ∧ m' 2 = m 2 ∧ m' 3 = 1 ∧ m' 4 = 0 ∧ m' 5 = n * n ∧
      ∀ a, 6 ≤ a → m' a = m a := by
  unfold mulNNStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have c4 := hasCodeAt_seq_right r2
  let m1 := Function.update m 3 1
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 4 n
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1, h0, h1])
  let m3 := Function.update m2 5 0
  have e3 : Exec P rZ _ _ m2 m3 1 := exec_const c3 m2
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    st 0 = n ∧ st 1 = 0 ∧ st 2 = m 2 ∧ st 3 = 1 ∧
    st 5 + st 4 * n = n * n ∧ ∀ a, 6 ≤ a → st a = m a
  have hInv3 : Inv m3 := ⟨by simp [m3, m2, m1, h0], by simp [m3, m2, m1, h1],
    by simp [m3, m2, m1], by simp [m3, m2, m1], by simp [m3, m2],
    fun a ha => by
      simp [m3, m2, m1, Function.update_of_ne (by omega : a ≠ 5),
        Function.update_of_ne (by omega : a ≠ 4), Function.update_of_ne (by omega : a ≠ 3)]⟩
  obtain ⟨m4, tw, ew, htw, ⟨h4_0, h4_1, h4_2, h4_3, h4_mul, h4_hi⟩, h4_4⟩ :=
    exec_whileNZ c4 Inv (fun st => st 4) 2 (by
      intro st ⟨s0, s1, s2, s3, smul, shi⟩ hnz
      have hbc := hasCodeAt_while_body c4
      have b1 := hasCodeAt_seq_left hbc; have b2 := hasCodeAt_seq_right hbc
      let a1 := Function.update st 5 (st 5 + n)
      have ea1 : Exec P rZ _ _ st a1 1 := exec_add_val b1 st (by rw [s0])
      let a2 := Function.update a1 4 (st 4 - 1)
      have ea2 : Exec P rZ _ _ a1 a2 1 := exec_sub_val b2 a1 (by simp [a1, s3])
      refine ⟨a2, 1 + 1, exec_seq ea1 ea2, le_rfl,
        ⟨by simp [a2, a1, s0], by simp [a2, a1, s1], by simp [a2, a1, s2], by simp [a2, a1, s3],
         ?_, fun a ha => by
          simp [a2, a1, Function.update_of_ne (by omega : a ≠ 4),
            Function.update_of_ne (by omega : a ≠ 5), shi a ha]⟩,
        by simp [a2, a1, s1], by simp [a2]; omega⟩
      simp only [a2, a1, Function.update_of_ne (by decide : (5 : ℕ) ≠ 4), Function.update_self]
      have h4pos : 1 ≤ st 4 := by omega
      have hsub : (st 4 - 1) * n + n = st 4 * n := by
        calc (st 4 - 1) * n + n = (st 4 - 1 + 1) * n := by ring
          _ = st 4 * n := by rw [Nat.sub_add_cancel h4pos]
      omega) n m3 hInv3 (by simp [m3, m2])
  refine ⟨m4, 1 + (1 + (1 + tw)), exec_seq e1 (exec_seq e2 (exec_seq e3 ew)), by omega,
    h4_0, h4_1, h4_2, h4_3, h4_4, by rw [h4_4, Nat.zero_mul, Nat.add_zero] at h4_mul; exact h4_mul, h4_hi⟩

private theorem exec_unpackBit {P : List Instr} {base thresh subVal off baseA b rest : ℕ}
    (hc : HasCodeAt P base ((unpackBitStmt thresh subVal off).compile rZ base))
    {m : ℕ → ℕ}
    (hb : b ≤ 1) (hsub : subVal = thresh + 1) (hrest : rest ≤ thresh)
    (h1 : m 1 = 0) (h2 : m 2 = b * subVal + rest) (h3 : m 3 = 1) (h6 : m 6 = baseA)
    (hbaseA : 60 ≤ baseA) (hoff : 1 ≤ off) (hm_off : m (baseA + off) = 0) :
    ∃ m' t, Exec P rZ base (unpackBitStmt thresh subVal off) m m' t ∧ t ≤ 10 ∧
      m' 2 = rest ∧ m' (baseA + off) = b ∧
      ∀ a, a ≠ 2 → a ≠ 4 → a ≠ baseA + off → m' a = m a := by
  unfold unpackBitStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  let m1 := Function.update m 4 thresh
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 4 ((b * subVal + rest) - thresh)
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_sub_val c2 m1 (by simp [m1, h2])
  by_cases hb0 : b = 0
  · subst hb0
    have hz : m2 4 = 0 := by simp [m2]; omega
    have e3 := exec_ifz_zero c3 hz (exec_nop m2)
    refine ⟨m2, 1 + (1 + (1 + 0)), exec_seq e1 (exec_seq e2 e3), by omega,
      by simp [m2, m1, h2],
      by simp [m2, m1, Function.update_of_ne (by omega : baseA + off ≠ 4), hm_off],
      fun a _ ha4 _ => by simp [m2, m1, Function.update_of_ne ha4]⟩
  · have hb1 : b = 1 := by omega
    subst hb1
    have hnz : m2 4 ≠ 0 := by simp [m2]; omega
    have heb := hasCodeAt_ifz_else c3
    have b1 := hasCodeAt_seq_left heb; have br1 := hasCodeAt_seq_right heb
    have b2 := hasCodeAt_seq_left br1; have br2 := hasCodeAt_seq_right br1
    have b3 := hasCodeAt_seq_left br2; have br3 := hasCodeAt_seq_right br2
    have b4 := hasCodeAt_seq_left br3; have b5 := hasCodeAt_seq_right br3
    let m3 := Function.update m2 4 subVal
    have e3 : Exec P rZ _ _ m2 m3 1 := exec_const b1 m2
    let m4 := Function.update m3 2 rest
    have e4 : Exec P rZ _ _ m3 m4 1 := exec_sub_val b2 m3 (by simp [m3, m2, m1, h2])
    let m5 := Function.update m4 4 off
    have e5 : Exec P rZ _ _ m4 m5 1 := exec_const b3 m4
    let m6 := Function.update m5 4 (baseA + off)
    have e6 : Exec P rZ _ _ m5 m6 1 := exec_add_val b4 m5 (by simp [m5, m4, m3, m2, m1, h6])
    let m7 := Function.update m6 (baseA + off) 1
    have e7 : Exec P rZ _ _ m6 m7 1 := exec_store_val b5 m6 (by simp [m6]) (by simp [m6, m5, m4, m3, m2, m1, h3])
    have eif := exec_ifz_nz c3 hnz (exec_seq e3 (exec_seq e4 (exec_seq e5 (exec_seq e6 e7))))
      (by simp [m7, m6, m5, m4, m3, m2, m1, Function.update_of_ne (by omega : (1 : ℕ) ≠ baseA + off), h1])
    refine ⟨m7, _, exec_seq e1 (exec_seq e2 eif), by omega,
      by simp [m7, m6, m5, m4, Function.update_of_ne (by omega : (2 : ℕ) ≠ baseA + off)],
      by simp [m7],
      fun a ha2 ha4 haoff => by
        simp [m7, m6, m5, m4, m3, m2, m1, Function.update_of_ne haoff,
          Function.update_of_ne ha4, Function.update_of_ne ha2]⟩

private theorem exec_unpackBits {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hc : HasCodeAt P base (unpackBitsStmt.compile rZ base))
    {m : ℕ → ℕ}
    (h0 : m 0 = n) (h1 : m 1 = 0)
    (h2 : m 2 = 8 * inputMem (encodeGraph G) 3 + 4 * inputMem (encodeGraph G) 4 +
                2 * inputMem (encodeGraph G) 5 + inputMem (encodeGraph G) 6)
    (h3 : m 3 = 1) (h5 : m 5 = n * n)
    (hhi : ∀ a, 6 ≤ a → m a = inputMem (encodeGraph G) a) :
    let m0 := inputMem (encodeGraph G)
    ∃ m' t, Exec P rZ base unpackBitsStmt m m' t ∧ t ≤ 45 ∧
      m' 0 = n ∧ m' 1 = 0 ∧ m' 3 = 1 ∧ m' 5 = n * n ∧ m' 6 = baseAdj n ∧
      (∀ k < 5, m' (baseAdj n + k) = m0 (2 + k)) ∧
      (∀ a, 7 ≤ a → a < 2 + n * n → m' a = m0 a) ∧
      (∀ a, baseAdj n + 5 ≤ a → m' a = 0) := by
  intro m0
  have hb3 : m0 3 ≤ 1 := encodeGraph_le_one G (by omega)
  have hb4 : m0 4 ≤ 1 := encodeGraph_le_one G (by omega)
  have hb5 : m0 5 ≤ 1 := encodeGraph_le_one G (by omega)
  have hb6 : m0 6 ≤ 1 := encodeGraph_le_one G (by omega)
  have hba_ge : 61 ≤ baseAdj n := by unfold baseAdj; nlinarith
  have hba_gt : 2 + n * n < baseAdj n := by unfold baseAdj; omega
  have hzero_init : ∀ a, baseAdj n ≤ a → m a = 0 := fun a ha => by
    rw [hhi a (by omega)]
    exact encodeGraph_get_ge G (by omega)
  unfold unpackBitsStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have r3 := hasCodeAt_seq_right r2
  have c4 := hasCodeAt_seq_left r3; have r4 := hasCodeAt_seq_right r3
  have c5 := hasCodeAt_seq_left r4; have c6 := hasCodeAt_seq_right r4
  let m1 := Function.update m 6 60
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 6 (baseAdj n)
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1, h5, baseAdj])
  have hm2_eq : ∀ a, a ≠ 6 → m2 a = m a := fun a ha => by simp [m2, m1, Function.update_of_ne ha]
  obtain ⟨m3, t3, e3, ht3, hm3_2, hm3_b3, hm3_keep⟩ :=
    exec_unpackBit (baseA := baseAdj n) (b := m0 3) (rest := 4 * m0 4 + 2 * m0 5 + m0 6) (m := m2)
      c3 hb3 rfl (by omega) (by rw [hm2_eq 1 (by decide), h1])
      (by rw [hm2_eq 2 (by decide), h2]; ring) (by rw [hm2_eq 3 (by decide), h3])
      (by simp [m2]) (by omega) (by omega)
      (by rw [hm2_eq _ (by omega)]; exact hzero_init _ (by omega))
  obtain ⟨m4, t4, e4, ht4, hm4_2, hm4_b4, hm4_keep⟩ :=
    exec_unpackBit (baseA := baseAdj n) (b := m0 4) (rest := 2 * m0 5 + m0 6) (m := m3)
      c4 hb4 rfl (by omega)
      (by rw [hm3_keep 1 (by decide) (by decide) (by omega), hm2_eq 1 (by decide), h1])
      (by rw [hm3_2]; ring)
      (by rw [hm3_keep 3 (by decide) (by decide) (by omega), hm2_eq 3 (by decide), h3])
      (by rw [hm3_keep 6 (by decide) (by decide) (by omega)]; simp [m2]) (by omega) (by omega)
      (by rw [hm3_keep _ (by omega) (by omega) (by omega), hm2_eq _ (by omega)]; exact hzero_init _ (by omega))
  obtain ⟨m5, t5, e5, ht5, hm5_2, hm5_b5, hm5_keep⟩ :=
    exec_unpackBit (baseA := baseAdj n) (b := m0 5) (rest := m0 6) (m := m4)
      c5 hb5 rfl (by omega)
      (by rw [hm4_keep 1 (by decide) (by decide) (by omega), hm3_keep 1 (by decide) (by decide) (by omega),
          hm2_eq 1 (by decide), h1])
      (by rw [hm4_2]; ring)
      (by rw [hm4_keep 3 (by decide) (by decide) (by omega), hm3_keep 3 (by decide) (by decide) (by omega),
          hm2_eq 3 (by decide), h3])
      (by rw [hm4_keep 6 (by decide) (by decide) (by omega), hm3_keep 6 (by decide) (by decide) (by omega)]; simp [m2])
      (by omega) (by omega)
      (by rw [hm4_keep _ (by omega) (by omega) (by omega), hm3_keep _ (by omega) (by omega) (by omega),
          hm2_eq _ (by omega)]; exact hzero_init _ (by omega))
  -- Now handle b6 via c6: ifz 2 nop { const 4 4; add 4 6 4; store 4 3 }
  have hm5_0 : m5 0 = n := by
    rw [hm5_keep 0 (by decide) (by decide) (by omega), hm4_keep 0 (by decide) (by decide) (by omega),
        hm3_keep 0 (by decide) (by decide) (by omega), hm2_eq 0 (by decide), h0]
  have hm5_1 : m5 1 = 0 := by
    rw [hm5_keep 1 (by decide) (by decide) (by omega), hm4_keep 1 (by decide) (by decide) (by omega),
        hm3_keep 1 (by decide) (by decide) (by omega), hm2_eq 1 (by decide), h1]
  have hm5_3 : m5 3 = 1 := by
    rw [hm5_keep 3 (by decide) (by decide) (by omega), hm4_keep 3 (by decide) (by decide) (by omega),
        hm3_keep 3 (by decide) (by decide) (by omega), hm2_eq 3 (by decide), h3]
  have hm5_5 : m5 5 = n * n := by
    rw [hm5_keep 5 (by decide) (by decide) (by omega), hm4_keep 5 (by decide) (by decide) (by omega),
        hm3_keep 5 (by decide) (by decide) (by omega), hm2_eq 5 (by decide), h5]
  have hm5_6 : m5 6 = baseAdj n := by
    rw [hm5_keep 6 (by decide) (by decide) (by omega), hm4_keep 6 (by decide) (by decide) (by omega),
        hm3_keep 6 (by decide) (by decide) (by omega)]; simp [m2]
  have hm5_keep_all : ∀ a, a ≠ 2 → a ≠ 4 → a ≠ 6 →
      a ≠ baseAdj n + 1 → a ≠ baseAdj n + 2 → a ≠ baseAdj n + 3 → m5 a = m a := by
    intro a ha2 ha4 ha6 hb1' hb2' hb3'
    rw [hm5_keep a ha2 ha4 hb3', hm4_keep a ha2 ha4 hb2', hm3_keep a ha2 ha4 hb1', hm2_eq a ha6]
  have hstep6 : ∀ {b6}, HasCodeAt P b6 ((Stmt.ifz 2 Stmt.nop (seqList [Stmt.op (Instr.const 4 4), Stmt.op (Instr.add 4 6 4), Stmt.op (Instr.store 4 3)])).compile rZ b6) →
      ∃ m6 t6, Exec P rZ b6 (Stmt.ifz 2 Stmt.nop (seqList [Stmt.op (Instr.const 4 4), Stmt.op (Instr.add 4 6 4), Stmt.op (Instr.store 4 3)])) m5 m6 t6 ∧ t6 ≤ 6 ∧
      m6 (baseAdj n + 4) = m0 6 ∧
      ∀ a, a ≠ 4 → a ≠ baseAdj n + 4 → m6 a = m5 a := by
    intro b6 hc6
    by_cases hb6z : m0 6 = 0
    · refine ⟨m5, 1, exec_ifz_zero hc6 (by rw [hm5_2, hb6z]) (exec_nop m5), by omega, ?_, fun _ _ _ => rfl⟩
      rw [hm5_keep_all _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hzero_init _ (by omega), hb6z]
    · have hb61 : m0 6 = 1 := by omega
      have heb := hasCodeAt_ifz_else hc6
      have k1 := hasCodeAt_seq_left heb; have kr1 := hasCodeAt_seq_right heb
      have k2 := hasCodeAt_seq_left kr1; have k3 := hasCodeAt_seq_right kr1
      let q1 := Function.update m5 4 4
      have eq1 : Exec P rZ _ _ m5 q1 1 := exec_const k1 m5
      let q2 := Function.update q1 4 (baseAdj n + 4)
      have eq2 : Exec P rZ _ _ q1 q2 1 := exec_add_val k2 q1 (by simp [q1, hm5_6])
      let q3 := Function.update q2 (baseAdj n + 4) 1
      have eq3 : Exec P rZ _ _ q2 q3 1 := exec_store_val k3 q2 (by simp [q2]) (by simp [q2, q1, hm5_3])
      refine ⟨q3, _, exec_ifz_nz hc6 (by rw [hm5_2, hb61]; omega) (exec_seq eq1 (exec_seq eq2 eq3))
        (by simp [q3, q2, q1, Function.update_of_ne (by omega : (1 : ℕ) ≠ baseAdj n + 4), hm5_1]),
        by omega, by simp [q3, hb61], fun a ha4 haoff => by
          simp [q3, q2, q1, Function.update_of_ne haoff, Function.update_of_ne ha4]⟩
  obtain ⟨m6, t6, e6, ht6, hm6_b6, hm6_keep⟩ := hstep6 c6
  refine ⟨m6, _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5 e6)))), by omega,
    by rw [hm6_keep 0 (by decide) (by omega), hm5_0],
    by rw [hm6_keep 1 (by decide) (by omega), hm5_1],
    by rw [hm6_keep 3 (by decide) (by omega), hm5_3],
    by rw [hm6_keep 5 (by decide) (by omega), hm5_5],
    by rw [hm6_keep 6 (by decide) (by omega), hm5_6],
    ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · rw [hm6_keep _ (by omega) (by omega),
          hm5_keep_all _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hzero_init _ (by omega)]
      exact (encodeGraph_get2 G hn).symm
    · rw [hm6_keep _ (by omega) (by omega), hm5_keep _ (by omega) (by omega) (by omega),
          hm4_keep _ (by omega) (by omega) (by omega), hm3_b3]
    · rw [hm6_keep _ (by omega) (by omega), hm5_keep _ (by omega) (by omega) (by omega), hm4_b4]
    · rw [hm6_keep _ (by omega) (by omega), hm5_b5]
    · exact hm6_b6
  · intro a ha1 ha2
    rw [hm6_keep a (by omega) (by omega),
        hm5_keep_all a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hhi a (by omega)
  · intro a ha
    rw [hm6_keep a (by omega) (by omega),
        hm5_keep_all a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hzero_init a (by omega)

private theorem exec_copyRestAdj {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hc : HasCodeAt P base (copyRestAdjStmt.compile rZ base))
    {m : ℕ → ℕ}
    (h0 : m 0 = n) (h1 : m 1 = 0) (h3 : m 3 = 1) (h5 : m 5 = n * n) (h6 : m 6 = baseAdj n)
    (hlo : ∀ k < 5, m (baseAdj n + k) = inputMem (encodeGraph G) (2 + k))
    (hmid : ∀ a, 7 ≤ a → a < 2 + n * n → m a = inputMem (encodeGraph G) a)
    (hzero : ∀ a, baseAdj n + 5 ≤ a → m a = 0) :
    ∃ m' t, Exec P rZ base copyRestAdjStmt m m' t ∧ t ≤ 7 * (n * n) + 10 ∧
      m' 0 = n ∧ m' 1 = 0 ∧ m' 2 = baseAdj n - 2 + m' 4 ∧ 7 ≤ m' 4 ∧
      (∀ k < n * n, m' (baseAdj n + k) = inputMem (encodeGraph G) (2 + k)) ∧
      (∀ a, baseWork n ≤ a → m' a = 0) := by
  let m0 := inputMem (encodeGraph G)
  have hba_ge : 61 ≤ baseAdj n := by unfold baseAdj; nlinarith
  have hbw_ge : baseAdj n + max 5 (n * n) ≤ baseWork n := by
    unfold baseAdj baseWork
    have : 2 * n * n = n * n + n * n := by ring
    omega
  unfold copyRestAdjStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have r3 := hasCodeAt_seq_right r2
  have c4 := hasCodeAt_seq_left r3; have r4 := hasCodeAt_seq_right r3
  have c5 := hasCodeAt_seq_left r4; have c6 := hasCodeAt_seq_right r4
  let m1 := Function.update m 4 7
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 2 5
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_const c2 m1
  let m3 := Function.update m2 2 (baseAdj n + 5)
  have e3 : Exec P rZ _ _ m2 m3 1 := exec_add_val c3 m2 (by simp [m2, m1, h6])
  let m4 := Function.update m3 6 5
  have e4 : Exec P rZ _ _ m3 m4 1 := exec_const c4 m3
  let m5 := Function.update m4 5 (n * n - 5)
  have e5 : Exec P rZ _ _ m4 m5 1 := exec_sub_val c5 m4 (by simp [m4, m3, m2, m1, h5])
  have hm5_hi : ∀ a, 7 ≤ a → m5 a = m a := fun a ha => by
    simp [m5, m4, m3, m2, m1, Function.update_of_ne (by omega : a ≠ 5),
      Function.update_of_ne (by omega : a ≠ 6), Function.update_of_ne (by omega : a ≠ 2),
      Function.update_of_ne (by omega : a ≠ 4)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    st 0 = n ∧ st 1 = 0 ∧ st 3 = 1 ∧ 7 ≤ st 4 ∧
    st 2 = baseAdj n - 2 + st 4 ∧
    st 4 + st 5 = 2 + max 5 (n * n) ∧
    (∀ k, k < st 4 - 2 → st (baseAdj n + k) = m0 (2 + k)) ∧
    (∀ a, 7 ≤ a → a < 2 + n * n → st a = m0 a) ∧
    (∀ a, baseWork n ≤ a → st a = 0)
  have hInv5 : Inv m5 := by
    refine ⟨by simp [m5, m4, m3, m2, m1, h0], by simp [m5, m4, m3, m2, m1, h1],
      by simp [m5, m4, m3, m2, m1, h3], by simp [m5, m4, m3, m2, m1],
      by simp [m5, m4, m3, m2, m1]; omega,
      by simp [m5, m4, m3, m2, m1]; omega,
      fun k hk => by
        simp [m5, m4, m3, m2, m1] at hk
        rw [hm5_hi _ (by omega)]; exact hlo k (by omega),
      fun a ha1 ha2 => by rw [hm5_hi a ha1]; exact hmid a ha1 ha2,
      fun a ha => by rw [hm5_hi a (by unfold baseWork at ha; omega)]; exact hzero a (by omega)⟩
  obtain ⟨m6, tw, ew, htw, ⟨h6_0, h6_1, _, h6_4ge, h6_2, h6_45, h6_copied, _, h6_zero⟩, h6_5⟩ :=
    exec_whileNZ c6 Inv (fun st => st 5) 5 (by
      intro st ⟨s0, s1, s3, s4ge, s2, s45, scop, smid, szero⟩ hnz
      have hbc := hasCodeAt_while_body c6
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have br2 := hasCodeAt_seq_right br1
      have b3 := hasCodeAt_seq_left br2; have br3 := hasCodeAt_seq_right br2
      have b4 := hasCodeAt_seq_left br3; have b5 := hasCodeAt_seq_right br3
      have hs4_lt : st 4 < 2 + n * n := by omega
      have hs2_gt : 2 + n * n < st 2 := by unfold baseAdj at *; omega
      have hs2_lt : st 2 < baseWork n := by unfold baseAdj baseWork at *; omega
      let a1 := Function.update st 6 (m0 (st 4))
      have ea1 : Exec P rZ _ _ st a1 1 := exec_load_val b1 st (smid (st 4) s4ge hs4_lt)
      let a2 := Function.update a1 (st 2) (m0 (st 4))
      have ea2 : Exec P rZ _ _ a1 a2 1 := exec_store_val b2 a1 (by simp [a1]) (by simp [a1])
      let a3 := Function.update a2 4 (st 4 + 1)
      have ea3 : Exec P rZ _ _ a2 a3 1 := exec_add_val b3 a2
        (by simp [a2, a1, Function.update_of_ne (by omega : (4 : ℕ) ≠ st 2),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ st 2), s3])
      let a4 := Function.update a3 2 (st 2 + 1)
      have ea4 : Exec P rZ _ _ a3 a4 1 := exec_add_val b4 a3
        (by simp [a3, a2, a1, Function.update_of_ne (by omega : (2 : ℕ) ≠ st 2),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ st 2), s3])
      let a5 := Function.update a4 5 (st 5 - 1)
      have ea5 : Exec P rZ _ _ a4 a5 1 := exec_sub_val b5 a4
        (by simp [a4, a3, a2, a1, Function.update_of_ne (by omega : (5 : ℕ) ≠ st 2),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ st 2), s3])
      have ha5_other : ∀ a, a ≠ 5 → a ≠ 2 → a ≠ 4 → a ≠ st 2 → a ≠ 6 → a5 a = st a := by
        intro a ha5 ha2 ha4 has2 ha6
        simp [a5, a4, a3, a2, a1, Function.update_of_ne ha5, Function.update_of_ne ha2,
          Function.update_of_ne ha4, Function.update_of_ne has2, Function.update_of_ne ha6]
      refine ⟨a5, 1 + (1 + (1 + (1 + 1))),
        exec_seq ea1 (exec_seq ea2 (exec_seq ea3 (exec_seq ea4 ea5))), le_rfl,
        ⟨by rw [ha5_other 0 (by decide) (by decide) (by decide) (by omega) (by decide), s0],
         by rw [ha5_other 1 (by decide) (by decide) (by decide) (by omega) (by decide), s1],
         by rw [ha5_other 3 (by decide) (by decide) (by decide) (by omega) (by decide), s3],
         by simp [a5, a4, a3]; omega,
         by simp [a5, a4, a3]; omega,
         by simp [a5, a4, a3]; omega,
         ?_,
         fun a ha1 ha2 => by rw [ha5_other a (by omega) (by omega) (by omega) (by omega) (by omega)]; exact smid a ha1 ha2,
         fun a ha => by rw [ha5_other a (by unfold baseWork at ha; omega) (by unfold baseWork at ha; omega)
            (by unfold baseWork at ha; omega) (by omega) (by unfold baseWork at ha; omega)]; exact szero a ha⟩,
        by rw [ha5_other 1 (by decide) (by decide) (by decide) (by omega) (by decide), s1],
        by simp [a5]; omega⟩
      intro k hk
      simp only [a5, a4, a3, Function.update_of_ne (by decide : (4 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 2), Function.update_self] at hk
      by_cases hkeq : k = st 4 - 2
      · have haddr : baseAdj n + k = st 2 := by omega
        have hsrc : 2 + k = st 4 := by omega
        rw [haddr, hsrc]
        simp [a5, a4, a3, a2, Function.update_of_ne (by omega : st 2 ≠ 5),
          Function.update_of_ne (by omega : st 2 ≠ 2), Function.update_of_ne (by omega : st 2 ≠ 4)]
      · rw [ha5_other (baseAdj n + k) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact scop k (by omega)) (n * n) m5 hInv5 (by simp [m5])
  refine ⟨m6, _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5 ew)))), by omega,
    h6_0, h6_1, h6_2, h6_4ge, fun k hk => h6_copied k (by omega), h6_zero⟩

private theorem exec_relocate {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hc : HasCodeAt P base (relocateStmt.compile rZ base)) :
    ∃ m' t, Exec P rZ base relocateStmt (inputMem (encodeGraph G)) m' t ∧
      t ≤ 8 * (n * n) + 4 * n + 85 ∧
      BaseInv n G m' ∧
      MatchingInv G (memMatch n m') (memMate n m') (memDegR n m') ∧
      (∀ a, baseWork n ≤ a → m' a = 0) := by
  unfold relocateStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have r3 := hasCodeAt_seq_right r2
  have c4 := hasCodeAt_seq_left r3; have c5 := hasCodeAt_seq_right r3
  obtain ⟨m1, e1, hm1_2, hm1_keep⟩ := exec_packBits (G := G) hn c1
  obtain ⟨m2, t2, e2, ht2, hm2_0, hm2_1, hm2_2, hm2_3, _, hm2_5, hm2_hi⟩ :=
    exec_mulNN (n := n) (m := m1) c2 (by rw [hm1_keep 0 (by decide), encodeGraph_get0])
                  (by rw [hm1_keep 1 (by decide), encodeGraph_get1])
  obtain ⟨m3, t3, e3, ht3, hm3_0, hm3_1, hm3_3, hm3_5, hm3_6, hm3_lo, hm3_mid, hm3_zero⟩ :=
    exec_unpackBits hn c3 hm2_0 hm2_1 (by rw [hm2_2, hm1_2]) hm2_3 hm2_5
      (fun a ha => by rw [hm2_hi a ha, hm1_keep a (by omega)])
  obtain ⟨m4, t4, e4, ht4, hm4_0, hm4_1, hm4_2, hm4_4ge, hm4_adj, hm4_zero⟩ :=
    exec_copyRestAdj hn c4 hm3_0 hm3_1 hm3_3 hm3_5 hm3_6 hm3_lo hm3_mid hm3_zero
  -- Execute initRegsStmt (14 instructions)
  unfold initRegsStmt seqList at c5 ⊢
  have d1 := hasCodeAt_seq_left c5; have dr1 := hasCodeAt_seq_right c5
  have d2 := hasCodeAt_seq_left dr1; have dr2 := hasCodeAt_seq_right dr1
  have d3 := hasCodeAt_seq_left dr2; have dr3 := hasCodeAt_seq_right dr2
  have d4 := hasCodeAt_seq_left dr3; have dr4 := hasCodeAt_seq_right dr3
  have d5 := hasCodeAt_seq_left dr4; have dr5 := hasCodeAt_seq_right dr4
  have d6 := hasCodeAt_seq_left dr5; have dr6 := hasCodeAt_seq_right dr5
  have d7 := hasCodeAt_seq_left dr6; have dr7 := hasCodeAt_seq_right dr6
  have d8 := hasCodeAt_seq_left dr7; have dr8 := hasCodeAt_seq_right dr7
  have d9 := hasCodeAt_seq_left dr8; have dr9 := hasCodeAt_seq_right dr8
  have d10 := hasCodeAt_seq_left dr9; have dr10 := hasCodeAt_seq_right dr9
  have d11 := hasCodeAt_seq_left dr10; have dr11 := hasCodeAt_seq_right dr10
  have d12 := hasCodeAt_seq_left dr11; have dr12 := hasCodeAt_seq_right dr11
  have d13 := hasCodeAt_seq_left dr12; have d14 := hasCodeAt_seq_right dr12
  let q1 := Function.update m4 4 (baseAdj n - 2)
  have eq1 : Exec P rZ _ _ m4 q1 1 := exec_sub_val d1 m4 (by rw [hm4_2]; omega)
  let q2 := Function.update q1 2 2
  have eq2 : Exec P rZ _ _ q1 q2 1 := exec_const d2 q1
  let q3 := Function.update q2 4 (baseAdj n)
  have eq3 : Exec P rZ _ _ q2 q3 1 := exec_add_val d3 q2 (by simp [q2, q1, baseAdj]; omega)
  let q4 := Function.update q3 rOne 1
  have eq4 : Exec P rZ _ _ q3 q4 1 := exec_const d4 q3
  let q5 := Function.update q4 rFive 5
  have eq5 : Exec P rZ _ _ q4 q5 1 := exec_const d5 q4
  let q6 := Function.update q5 rBaseVisL (baseAdj n + baseAdj n)
  have eq6 : Exec P rZ _ _ q5 q6 1 := exec_add_val d6 q5 (by simp [q5, q4, q3])
  let q7 := Function.update q6 rTmp 50
  have eq7 : Exec P rZ _ _ q6 q7 1 := exec_const d7 q6
  let q8 := Function.update q7 rBaseVisL (baseWork n)
  have eq8 : Exec P rZ _ _ q7 q8 1 := exec_sub_val d8 q7 (by
    simp only [q7, q6, Function.update_of_ne (by decide : rBaseVisL ≠ rTmp), Function.update_self, baseAdj, baseWork]
    have : 2 * n * n = n * n + n * n := by ring
    omega)
  have hq8_0 : q8 rN = n := by simp [q8, q7, q6, q5, q4, q3, q2, q1, hm4_0]
  let q9 := Function.update q8 rBaseVisR (baseWork n + n)
  have eq9 : Exec P rZ _ _ q8 q9 1 := exec_add_val d9 q8 (by rw [hq8_0]; simp [q8])
  let q10 := Function.update q9 rBaseC (baseWork n + 2 * n)
  have eq10 : Exec P rZ _ _ q9 q10 1 := exec_add_val d10 q9 (by simp [q9, hq8_0]; omega)
  let q11 := Function.update q10 rBaseMate (baseWork n + 3 * n)
  have eq11 : Exec P rZ _ _ q10 q11 1 := exec_add_val d11 q10 (by simp [q10, q9, hq8_0]; omega)
  let q12 := Function.update q11 rBaseMatch (baseWork n + 4 * n)
  have eq12 : Exec P rZ _ _ q11 q12 1 := exec_add_val d12 q11 (by simp [q11, q10, q9, hq8_0]; omega)
  let q13 := Function.update q12 rBaseDegR (baseWork n + 5 * n)
  have eq13 : Exec P rZ _ _ q12 q13 1 := exec_add_val d13 q12 (by simp [q12, q11, q10, q9, hq8_0]; omega)
  let q14 := Function.update q13 rBaseParR (baseWork n + 6 * n)
  have eq14 : Exec P rZ _ _ q13 q14 1 := exec_add_val d14 q13 (by simp [q13, q12, q11, q10, q9, hq8_0]; omega)
  have hq14_hi : ∀ a, 60 ≤ a → q14 a = m4 a := fun a ha => by
    simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1,
      Function.update_of_ne (by omega : a ≠ 11), Function.update_of_ne (by omega : a ≠ 10),
      Function.update_of_ne (by omega : a ≠ 9), Function.update_of_ne (by omega : a ≠ 8),
      Function.update_of_ne (by omega : a ≠ 7), Function.update_of_ne (by omega : a ≠ 6),
      Function.update_of_ne (by omega : a ≠ 5), Function.update_of_ne (by omega : a ≠ 26),
      Function.update_of_ne (by omega : a ≠ 3), Function.update_of_ne (by omega : a ≠ 2),
      Function.update_of_ne (by omega : a ≠ 4)]
  have hbase : BaseInv n G q14 := by
    refine ⟨hn,
      by simp [q14, q13, q12, q11, q10, q9, hq8_0],
      by simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, hm4_1],
      by simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4],
      by simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5],
      by simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3],
      by simp [q14, q13, q12, q11, q10, q9, q8],
      by simp [q14, q13, q12, q11, q10, q9],
      by simp [q14, q13, q12, q11, q10],
      by simp [q14, q13, q12, q11],
      by simp [q14, q13, q12],
      by simp [q14, q13],
      by simp [q14],
      ?_⟩
    intro u v
    have hlt : u.val * n + v.val < n * n := by
      have hu := u.isLt; have hv := v.isLt
      calc u.val * n + v.val < u.val * n + n := by omega
        _ = (u.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [hq14_hi _ (by unfold baseAdj; omega), Nat.add_assoc, hm4_adj _ hlt, ← Nat.add_assoc]
    exact encodeGraph_get_adj G u v
  have hzero14 : ∀ a, baseWork n ≤ a → q14 a = 0 := fun a ha => by
    rw [hq14_hi a (by unfold baseWork at ha; omega)]
    exact hm4_zero a ha
  have hm_match : memMatch n q14 = fun _ => 0 := by
    funext u; exact hzero14 _ (by omega)
  have hm_mate : memMate n q14 = fun _ => 0 := by
    funext u; exact hzero14 _ (by omega)
  have hm_deg : memDegR n q14 = fun _ => 0 := by
    funext u; exact hzero14 _ (by omega)
  have e5 := exec_seq eq1 (exec_seq eq2 (exec_seq eq3 (exec_seq eq4 (exec_seq eq5 (exec_seq eq6
    (exec_seq eq7 (exec_seq eq8 (exec_seq eq9 (exec_seq eq10 (exec_seq eq11
      (exec_seq eq12 (exec_seq eq13 eq14))))))))))))
  refine ⟨q14, _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 e5))), by omega,
    hbase, ?_, hzero14⟩
  rw [hm_match, hm_mate, hm_deg]
  exact matchingInv_init G hn

/-! #### 2. Reset Visited Arrays & BFS Waves (`resetVisStmt`, `waveLRStmt`, `waveRLStmt`, `bfsWavesStmt`) -/

private theorem exec_resetVis {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (resetVisStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : BaseInv n G m) (hOuter : m rOuter = 1) :
    ∃ m' t, Exec P rZ base resetVisStmt m m' t ∧ t ≤ 12 * n + 6 ∧
      BaseInv n G m' ∧ m' rOuter = 1 ∧
      memVisL n m' = (fun u => 1 - memMatch n m u) ∧
      memVisR n m' = (fun _ => 0) ∧
      (∀ a, baseWork n + 2 * n ≤ a → m' a = m a) := by
  unfold resetVisStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  let m1 := Function.update m rU 0
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 rRemU n
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1, hinv.reg_N, hinv.reg_Z])
  have hinv2 : BaseInv n G m2 :=
    baseInv_update_scratch (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide)
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rOuter = 1 ∧ st rU + st rRemU = n ∧
    (∀ u : Fin n, u.val < st rU → memVisL n st u = 1 - memMatch n m u ∧ memVisR n st u = 0) ∧
    (∀ a, baseWork n + 2 * n ≤ a → st a = m a)
  have hInv2 : Inv m2 := ⟨hinv2, by simp [m2, m1, hOuter], by simp [m2, m1],
    fun u hu => by simp [m2, m1] at hu,
    fun a ha => by
      simp [m2, m1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemU),
        Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rU)]⟩
  obtain ⟨m3, tw, ew, htw, ⟨h3_inv, h3_out, h3_ur, h3_done, h3_hi⟩, h3_rem⟩ :=
    exec_whileNZ c3 Inv (fun st => st rRemU) 9 (by
      intro st ⟨sinv, sOut, sUR, sDone, sHi⟩ hnz
      have hu_lt : st rU < n := by omega
      let cur : Fin n := ⟨st rU, hu_lt⟩
      have hbc := hasCodeAt_while_body c3
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have br2 := hasCodeAt_seq_right br1
      have b3 := hasCodeAt_seq_left br2; have br3 := hasCodeAt_seq_right br2
      have b4 := hasCodeAt_seq_left br3; have br4 := hasCodeAt_seq_right br3
      have b5 := hasCodeAt_seq_left br4; have br5 := hasCodeAt_seq_right br4
      have b6 := hasCodeAt_seq_left br5; have br6 := hasCodeAt_seq_right br5
      have b7 := hasCodeAt_seq_left br6; have br7 := hasCodeAt_seq_right br6
      have b8 := hasCodeAt_seq_left br7; have b9 := hasCodeAt_seq_right br7
      let a1 := Function.update st rPtr (baseWork n + 4 * n + cur.val)
      have ea1 : Exec P rZ _ _ st a1 1 := exec_add_val b1 st (by rw [sinv.reg_BaseMatch])
      let a2 := Function.update a1 rVal (memMatch n m cur)
      have ea2 : Exec P rZ _ _ a1 a2 1 := exec_load_val b2 a1 (by
        simp only [a1, Function.update_self, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + cur.val ≠ rPtr)]
        exact sHi _ (by omega))
      let a3 := Function.update a2 rTmp (1 - memMatch n m cur)
      have ea3 : Exec P rZ _ _ a2 a3 1 := exec_sub_val b3 a2 (by simp [a2, a1, sinv.reg_One])
      let a4 := Function.update a3 rPtr (baseWork n + cur.val)
      have ea4 : Exec P rZ _ _ a3 a4 1 := exec_add_val b4 a3 (by simp [a3, a2, a1, sinv.reg_BaseVisL, cur])
      let a5 := Function.update a4 (baseWork n + cur.val) (1 - memMatch n m cur)
      have ea5 : Exec P rZ _ _ a4 a5 1 := exec_store_val b5 a4 (by simp [a4]) (by simp [a4, a3])
      let a6 := Function.update a5 rPtr (baseWork n + n + cur.val)
      have ea6 : Exec P rZ _ _ a5 a6 1 := exec_add_val b6 a5 (by
        simp [a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rBaseVisR ≠ baseWork n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rU ≠ baseWork n + cur.val),
          sinv.reg_BaseVisR, cur])
      let a7 := Function.update a6 (baseWork n + n + cur.val) 0
      have ea7 : Exec P rZ _ _ a6 a7 1 := exec_store_val b7 a6 (by simp [a6]) (by
        simp [a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rZ ≠ baseWork n + cur.val), sinv.reg_Z])
      let a8 := Function.update a7 rU (st rU + 1)
      have ea8 : Exec P rZ _ _ a7 a8 1 := exec_add_val b8 a7 (by
        simp [a7, a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rU ≠ baseWork n + n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rU ≠ baseWork n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rOne ≠ baseWork n + n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rOne ≠ baseWork n + cur.val),
          sinv.reg_One])
      let a9 := Function.update a8 rRemU (st rRemU - 1)
      have ea9 : Exec P rZ _ _ a8 a9 1 := exec_sub_val b9 a8 (by
        simp [a8, a7, a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rRemU ≠ baseWork n + n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rRemU ≠ baseWork n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rOne ≠ baseWork n + n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rOne ≠ baseWork n + cur.val),
          sinv.reg_One])
      have ha9_inv : BaseInv n G a9 :=
        baseInv_update_scratch (baseInv_update_scratch
          (baseInv_update (baseInv_update_scratch
            (baseInv_update (baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch
              (baseInv_update_scratch sinv (by decide) (by decide)) (by decide) (by decide))
              (by decide) (by decide)) (by decide) (by decide)) (Or.inr (by omega)))
            (by decide) (by decide)) (Or.inr (by omega)))
          (by decide) (by decide)) (by decide) (by decide)
      have ha9_other : ∀ a, a ≠ rRemU → a ≠ rU → a ≠ baseWork n + n + cur.val →
          a ≠ baseWork n + cur.val → a ≠ rPtr → a ≠ rTmp → a ≠ rVal → a9 a = st a := by
        intro a h1 h2 h3 h4 h5 h6 h7
        simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5,
          Function.update_of_ne h6, Function.update_of_ne h7]
      refine ⟨a9, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))),
        exec_seq ea1 (exec_seq ea2 (exec_seq ea3 (exec_seq ea4 (exec_seq ea5
          (exec_seq ea6 (exec_seq ea7 (exec_seq ea8 ea9))))))), le_rfl,
        ⟨ha9_inv,
         by rw [ha9_other rOuter (by decide) (by decide) (by unfold baseWork; omega)
                (by unfold baseWork; omega) (by decide) (by decide) (by decide), sOut],
         by simp [a9, a8]; omega,
         ?_,
         fun a ha => by
           rw [ha9_other a (by unfold baseWork at ha; omega) (by unfold baseWork at ha; omega)
               (by omega) (by omega) (by unfold baseWork at ha; omega)
               (by unfold baseWork at ha; omega) (by unfold baseWork at ha; omega)]
           exact sHi a ha⟩,
        ha9_inv.reg_Z, by simp [a9]; omega⟩
      intro u hu
      simp only [a9, a8, Function.update_of_ne (by decide : rU ≠ rRemU), Function.update_self] at hu
      by_cases huc : u = cur
      · subst huc
        refine ⟨?_, ?_⟩
        · simp [memVisL, a9, a8, a7, a6, a5,
            Function.update_of_ne (by unfold baseWork; omega : baseWork n + cur.val ≠ rRemU),
            Function.update_of_ne (by unfold baseWork; omega : baseWork n + cur.val ≠ rU),
            Function.update_of_ne (by omega : baseWork n + cur.val ≠ baseWork n + n + cur.val),
            Function.update_of_ne (by unfold baseWork; omega : baseWork n + cur.val ≠ rPtr)]
        · simp [memVisR, a9, a8, a7,
            Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + cur.val ≠ rRemU),
            Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + cur.val ≠ rU)]
      · have hlt' : u.val < st rU := by have := Fin.val_ne_of_ne huc; dsimp [cur] at this; omega
        have ⟨hL, hR⟩ := sDone u hlt'
        refine ⟨?_, ?_⟩
        · rw [memVisL, ha9_other _ (by unfold baseWork; omega) (by unfold baseWork; omega)
              (by omega) (by have := Fin.val_ne_of_ne huc; omega)
              (by unfold baseWork; omega) (by unfold baseWork; omega) (by unfold baseWork; omega)]
          exact hL
        · rw [memVisR, ha9_other _ (by unfold baseWork; omega) (by unfold baseWork; omega)
              (by have := Fin.val_ne_of_ne huc; omega) (by omega)
              (by unfold baseWork; omega) (by unfold baseWork; omega) (by unfold baseWork; omega)]
          exact hR) n m2 hInv2 (by simp [m2])
  refine ⟨m3, _, exec_seq e1 (exec_seq e2 ew), by omega, h3_inv, h3_out, ?_, ?_, h3_hi⟩
  · funext u; exact (h3_done u (by have := u.isLt; omega)).1
  · funext u; exact (h3_done u (by have := u.isLt; omega)).2

private theorem exec_waveLRInnerCheck {P : List Instr} {base n w : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (waveLRInnerCheckStmt.compile rZ base))
    {m0 st : ℕ → ℕ} {u v : Fin n} {rankL rankR : Fin n → ℕ}
    (hinv : BaseInv n G st) (hOuter : st rOuter = 1) (hWave : st rWave = m0 rWave)
    (hU : st rU = u.val) (hRemU : st rRemU = m0 rRemU)
    (hRow : st rRowPtr = baseAdj n + u.val * n)
    (hV : st rV = v.val) (hRemV : st rRemV = m0 rRemV)
    (hu_vis : memVisL n st u = 1)
    (hr : ReachRanks G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st)
            (memParR n st) rankL rankR w (w + 1)) :
    ∃ st' t rankR', Exec P rZ base waveLRInnerCheckStmt st st' t ∧ t ≤ 12 ∧
      BaseInv n G st' ∧ st' rOuter = 1 ∧ st' rWave = m0 rWave ∧
      st' rU = u.val ∧ st' rRemU = m0 rRemU ∧ st' rRowPtr = baseAdj n + u.val * n ∧
      st' rV = v.val ∧ st' rRemV = m0 rRemV ∧
      memVisL n st' = memVisL n st ∧ memMatch n st' = memMatch n st ∧
      memMate n st' = memMate n st ∧ memDegR n st' = memDegR n st ∧
      ReachRanks G (memMatch n st') (memMate n st') (memVisL n st') (memVisR n st')
        (memParR n st') rankL rankR' w (w + 1) ∧
      (∀ x : Fin n, memVisR n st x = 1 → memVisR n st' x = 1) ∧
      (∀ x : Fin n, memVisR n st' x = 1 → memVisR n st x = 1 ∨ (x = v ∧ G.Adj u v)) ∧
      (G.Adj u v → memVisR n st' v = 1) := by
  unfold waveLRInnerCheckStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  let a1 := Function.update st rPtr (baseAdj n + u.val * n + v.val)
  have e1 : Exec P rZ _ _ st a1 1 := exec_add_val c1 st (by rw [hRow, hV])
  let a2 := Function.update a1 rVal (@ite ℕ (G.Adj u v) (Classical.propDecidable _) 1 0)
  have e2 : Exec P rZ _ _ a1 a2 1 := exec_load_val c2 a1 (by
    simp only [a1, Function.update_self,
      Function.update_of_ne (by unfold baseAdj; omega : baseAdj n + u.val * n + v.val ≠ rPtr)]
    exact hinv.arr_Adj u v)
  have ha2_inv : BaseInv n G a2 :=
    baseInv_update_scratch (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide)
  have ha2_arr : ∀ a, baseWork n ≤ a → a2 a = st a := fun a ha => by
    simp [a2, a1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr)]
  have ha2_visL : memVisL n a2 = memVisL n st := by funext x; exact ha2_arr _ (by omega)
  have ha2_visR : memVisR n a2 = memVisR n st := by funext x; exact ha2_arr _ (by omega)
  have ha2_parR : memParR n a2 = memParR n st := by funext x; exact ha2_arr _ (by omega)
  have ha2_match : memMatch n a2 = memMatch n st := by funext x; exact ha2_arr _ (by omega)
  have ha2_mate : memMate n a2 = memMate n st := by funext x; exact ha2_arr _ (by omega)
  have ha2_degR : memDegR n a2 = memDegR n st := by funext x; exact ha2_arr _ (by omega)
  by_cases hadj : G.Adj u v
  · have ha2_nz : a2 rVal ≠ 0 := by simp [a2, hadj]
    have heb := hasCodeAt_ifz_else c3
    have b1 := hasCodeAt_seq_left heb; have br1 := hasCodeAt_seq_right heb
    have b2 := hasCodeAt_seq_left br1; have b3 := hasCodeAt_seq_right br1
    let a3 := Function.update a2 rPtr (baseWork n + n + v.val)
    have e3 : Exec P rZ _ _ a2 a3 1 := exec_add_val b1 a2 (by simp [a2, a1, hinv.reg_BaseVisR, hV])
    let a4 := Function.update a3 rVal (memVisR n st v)
    have e4 : Exec P rZ _ _ a3 a4 1 := exec_load_val b2 a3 (by
      simp only [a3, Function.update_self,
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + v.val ≠ rPtr)]
      exact ha2_arr _ (by omega))
    have ha4_inv : BaseInv n G a4 :=
      baseInv_update_scratch (baseInv_update_scratch ha2_inv (by decide) (by decide)) (by decide) (by decide)
    have ha4_arr : ∀ a, baseWork n ≤ a → a4 a = st a := fun a ha => by
      simp [a4, a3, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
        Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr), ha2_arr a ha]
    by_cases hv0 : memVisR n st v = 0
    · have ha4_z : a4 rVal = 0 := by simp [a4, hv0]
      have htb := hasCodeAt_ifz_then b3
      have t1 := hasCodeAt_seq_left htb; have tr1 := hasCodeAt_seq_right htb
      have t2 := hasCodeAt_seq_left tr1; have t3 := hasCodeAt_seq_right tr1
      let a5 := Function.update a4 (baseWork n + n + v.val) 1
      have e5 : Exec P rZ _ _ a4 a5 1 := exec_store_val t1 a4 (by simp [a4, a3]) (by simp [a4, a3, a2, a1, hinv.reg_One])
      let a6 := Function.update a5 rPtr (baseWork n + 6 * n + v.val)
      have e6 : Exec P rZ _ _ a5 a6 1 := exec_add_val t2 a5 (by
        simp [a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rBaseParR ≠ baseWork n + n + v.val),
          Function.update_of_ne (by unfold baseWork; omega : rV ≠ baseWork n + n + v.val),
          hinv.reg_BaseParR, hV])
      let a7 := Function.update a6 (baseWork n + 6 * n + v.val) u.val
      have e7 : Exec P rZ _ _ a6 a7 1 := exec_store_val t3 a6 (by simp [a6]) (by
        simp [a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rU ≠ baseWork n + n + v.val), hU])
      have ha7_inv : BaseInv n G a7 :=
        baseInv_update (baseInv_update_scratch (baseInv_update ha4_inv (Or.inr (by omega)))
          (by decide) (by decide)) (Or.inr (by omega))
      have ha7_visL : memVisL n a7 = memVisL n st := by
        funext x; simp only [memVisL, a7, a6, a5,
          Function.update_of_ne (by have := x.isLt; omega : baseWork n + x.val ≠ baseWork n + 6 * n + v.val),
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + x.val ≠ rPtr),
          Function.update_of_ne (by have := x.isLt; omega : baseWork n + x.val ≠ baseWork n + n + v.val)]
        exact ha4_arr _ (by omega)
      have ha7_match : memMatch n a7 = memMatch n st := by
        funext x; simp only [memMatch, a7, a6, a5,
          Function.update_of_ne (by have := x.isLt; omega : baseWork n + 4 * n + x.val ≠ baseWork n + 6 * n + v.val),
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + x.val ≠ rPtr),
          Function.update_of_ne (by have := v.isLt; omega : baseWork n + 4 * n + x.val ≠ baseWork n + n + v.val)]
        exact ha4_arr _ (by omega)
      have ha7_mate : memMate n a7 = memMate n st := by
        funext x; simp only [memMate, a7, a6, a5,
          Function.update_of_ne (by have := x.isLt; omega : baseWork n + 3 * n + x.val ≠ baseWork n + 6 * n + v.val),
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + x.val ≠ rPtr),
          Function.update_of_ne (by have := v.isLt; omega : baseWork n + 3 * n + x.val ≠ baseWork n + n + v.val)]
        exact ha4_arr _ (by omega)
      have ha7_degR : memDegR n a7 = memDegR n st := by
        funext x; simp only [memDegR, a7, a6, a5,
          Function.update_of_ne (by have := x.isLt; omega : baseWork n + 5 * n + x.val ≠ baseWork n + 6 * n + v.val),
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + 5 * n + x.val ≠ rPtr),
          Function.update_of_ne (by have := v.isLt; omega : baseWork n + 5 * n + x.val ≠ baseWork n + n + v.val)]
        exact ha4_arr _ (by omega)
      have ha7_visR : memVisR n a7 = Function.update (memVisR n st) v 1 := by
        funext x
        simp only [memVisR, a7, a6, a5,
          Function.update_of_ne (by have := x.isLt; omega : baseWork n + n + x.val ≠ baseWork n + 6 * n + v.val),
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + x.val ≠ rPtr)]
        by_cases hxv : x = v
        · subst hxv; simp
        · have hne : baseWork n + n + x.val ≠ baseWork n + n + v.val := by have := Fin.val_ne_of_ne hxv; omega
          rw [Function.update_of_ne hne, Function.update_of_ne hxv]
          exact ha4_arr _ (by omega)
      have ha7_parR : memParR n a7 = Function.update (memParR n st) v u.val := by
        funext x
        simp only [memParR, a7]
        by_cases hxv : x = v
        · subst hxv; simp
        · have hne : baseWork n + 6 * n + x.val ≠ baseWork n + 6 * n + v.val := by have := Fin.val_ne_of_ne hxv; omega
          rw [Function.update_of_ne hne, Function.update_of_ne hxv]
          simp only [a6, a5,
            Function.update_of_ne (by unfold baseWork; omega : baseWork n + 6 * n + x.val ≠ rPtr),
            Function.update_of_ne (by have := v.isLt; omega : baseWork n + 6 * n + x.val ≠ baseWork n + n + v.val)]
          exact ha4_arr _ (by omega)
      have ha7_reg : ∀ r < 24, a7 r = st r := fun r hr => by
        simp [a7, a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : r ≠ baseWork n + 6 * n + v.val),
          Function.update_of_ne (by omega : r ≠ rPtr),
          Function.update_of_ne (by unfold baseWork; omega : r ≠ baseWork n + n + v.val),
          Function.update_of_ne (by omega : r ≠ rVal)]
      have e_in := exec_ifz_zero b3 ha4_z (exec_seq e5 (exec_seq e6 e7))
      have e_out := exec_ifz_nz c3 ha2_nz (exec_seq e3 (exec_seq e4 e_in)) ha7_inv.reg_Z
      refine ⟨a7, _, Function.update rankR v (w + 1), exec_seq e1 (exec_seq e2 e_out), by omega,
        ha7_inv,
        by rw [ha7_reg rOuter (by decide), hOuter],
        by rw [ha7_reg rWave (by decide), hWave],
        by rw [ha7_reg rU (by decide), hU],
        by rw [ha7_reg rRemU (by decide), hRemU],
        by rw [ha7_reg rRowPtr (by decide), hRow],
        by rw [ha7_reg rV (by decide), hV],
        by rw [ha7_reg rRemV (by decide), hRemV],
        ha7_visL, ha7_match, ha7_mate, ha7_degR, ?_, ?_, ?_, ?_⟩
      · rw [ha7_match, ha7_mate, ha7_visL, ha7_visR, ha7_parR]
        exact reachRanks_stepLR hr hu_vis hadj hv0
      · intro x hx; rw [ha7_visR]
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [Function.update_of_ne hxv, hx]
      · intro x hx; rw [ha7_visR] at hx
        by_cases hxv : x = v
        · exact Or.inr ⟨hxv, hadj⟩
        · left; simpa [Function.update_of_ne hxv] using hx
      · intro _; rw [ha7_visR]; simp
    · have ha4_nz : a4 rVal ≠ 0 := by simp [a4, hv0]
      have hv1 : memVisR n st v = 1 := by have := hr.visR_le v; omega
      have e_in := exec_ifz_nz b3 ha4_nz (exec_nop a4) ha4_inv.reg_Z
      have e_out := exec_ifz_nz c3 ha2_nz (exec_seq e3 (exec_seq e4 e_in)) ha4_inv.reg_Z
      have ha4_reg : ∀ r < 24, a4 r = st r := fun r hr => by
        simp [a4, a3, a2, a1, Function.update_of_ne (by omega : r ≠ rVal),
          Function.update_of_ne (by omega : r ≠ rPtr)]
      have hsame_visL : memVisL n a4 = memVisL n st := by funext x; exact ha4_arr _ (by omega)
      have hsame_visR : memVisR n a4 = memVisR n st := by funext x; exact ha4_arr _ (by omega)
      have hsame_parR : memParR n a4 = memParR n st := by funext x; exact ha4_arr _ (by omega)
      have hsame_match : memMatch n a4 = memMatch n st := by funext x; exact ha4_arr _ (by omega)
      have hsame_mate : memMate n a4 = memMate n st := by funext x; exact ha4_arr _ (by omega)
      have hsame_degR : memDegR n a4 = memDegR n st := by funext x; exact ha4_arr _ (by omega)
      refine ⟨a4, _, rankR, exec_seq e1 (exec_seq e2 e_out), by omega, ha4_inv,
        by rw [ha4_reg rOuter (by decide), hOuter],
        by rw [ha4_reg rWave (by decide), hWave],
        by rw [ha4_reg rU (by decide), hU],
        by rw [ha4_reg rRemU (by decide), hRemU],
        by rw [ha4_reg rRowPtr (by decide), hRow],
        by rw [ha4_reg rV (by decide), hV],
        by rw [ha4_reg rRemV (by decide), hRemV],
        hsame_visL, hsame_match, hsame_mate, hsame_degR,
        by rw [hsame_match, hsame_mate, hsame_visL, hsame_visR, hsame_parR]; exact hr,
        fun x hx => by rw [hsame_visR]; exact hx,
        fun x hx => by rw [hsame_visR] at hx; exact Or.inl hx,
        fun _ => by rw [hsame_visR]; exact hv1⟩
  · have ha2_z : a2 rVal = 0 := by simp [a2, hadj]
    have e_out := exec_ifz_zero c3 ha2_z (exec_nop a2)
    have ha2_reg : ∀ r < 24, a2 r = st r := fun r hr => by
      simp [a2, a1, Function.update_of_ne (by omega : r ≠ rVal),
        Function.update_of_ne (by omega : r ≠ rPtr)]
    refine ⟨a2, _, rankR, exec_seq e1 (exec_seq e2 e_out), by omega, ha2_inv,
      by rw [ha2_reg rOuter (by decide), hOuter],
      by rw [ha2_reg rWave (by decide), hWave],
      by rw [ha2_reg rU (by decide), hU],
      by rw [ha2_reg rRemU (by decide), hRemU],
      by rw [ha2_reg rRowPtr (by decide), hRow],
      by rw [ha2_reg rV (by decide), hV],
      by rw [ha2_reg rRemV (by decide), hRemV],
      ha2_visL, ha2_match, ha2_mate, ha2_degR,
      by rw [ha2_match, ha2_mate, ha2_visL, ha2_visR, ha2_parR]; exact hr,
      fun x hx => by rw [ha2_visR]; exact hx,
      fun x hx => by rw [ha2_visR] at hx; exact Or.inl hx,
      fun h => absurd h hadj⟩

private theorem exec_waveLRInner {P : List Instr} {base n w : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (waveLRInnerStmt.compile rZ base))
    {m : ℕ → ℕ} {u : Fin n} {rankL rankR : Fin n → ℕ}
    (hinv : BaseInv n G m) (hOuter : m rOuter = 1)
    (hU : m rU = u.val) (hRow : m rRowPtr = baseAdj n + u.val * n)
    (hu_vis : memVisL n m u = 1)
    (hr : ReachRanks G (memMatch n m) (memMate n m) (memVisL n m) (memVisR n m)
            (memParR n m) rankL rankR w (w + 1)) :
    ∃ m' t rankR', Exec P rZ base waveLRInnerStmt m m' t ∧ t ≤ 16 * n + 5 ∧
      BaseInv n G m' ∧ m' rOuter = 1 ∧ m' rWave = m rWave ∧
      m' rU = u.val ∧ m' rRemU = m rRemU ∧ m' rRowPtr = baseAdj n + u.val * n ∧
      memVisL n m' = memVisL n m ∧ memMatch n m' = memMatch n m ∧
      memMate n m' = memMate n m ∧ memDegR n m' = memDegR n m ∧
      ReachRanks G (memMatch n m') (memMate n m') (memVisL n m') (memVisR n m')
        (memParR n m') rankL rankR' w (w + 1) ∧
      (∀ v : Fin n, memVisR n m v = 1 → memVisR n m' v = 1) ∧
      (∀ v : Fin n, memVisR n m' v = 1 → memVisR n m v = 1 ∨ G.Adj u v) ∧
      (∀ v : Fin n, G.Adj u v → memVisR n m' v = 1) := by
  unfold waveLRInnerStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  let m1 := Function.update m rV 0
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 rRemV n
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1, hinv.reg_N, hinv.reg_Z])
  have hinv2 : BaseInv n G m2 :=
    baseInv_update_scratch (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide)
  have hm2_arr : ∀ a, baseWork n ≤ a → m2 a = m a := fun a ha => by
    simp [m2, m1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemV),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rV)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rOuter = 1 ∧ st rWave = m rWave ∧
    st rU = u.val ∧ st rRemU = m rRemU ∧ st rRowPtr = baseAdj n + u.val * n ∧
    st rV + st rRemV = n ∧
    memVisL n st = memVisL n m ∧ memMatch n st = memMatch n m ∧
    memMate n st = memMate n m ∧ memDegR n st = memDegR n m ∧
    (∃ rR, ReachRanks G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st)
             (memParR n st) rankL rR w (w + 1)) ∧
    (∀ v : Fin n, memVisR n m v = 1 → memVisR n st v = 1) ∧
    (∀ v : Fin n, memVisR n st v = 1 → memVisR n m v = 1 ∨ G.Adj u v) ∧
    (∀ v : Fin n, v.val < st rV → G.Adj u v → memVisR n st v = 1)
  have hInv2 : Inv m2 := by
    have hL : memVisL n m2 = memVisL n m := by funext x; exact hm2_arr _ (by omega)
    have hR : memVisR n m2 = memVisR n m := by funext x; exact hm2_arr _ (by omega)
    have hP : memParR n m2 = memParR n m := by funext x; exact hm2_arr _ (by omega)
    have hM : memMatch n m2 = memMatch n m := by funext x; exact hm2_arr _ (by omega)
    have hMt : memMate n m2 = memMate n m := by funext x; exact hm2_arr _ (by omega)
    have hD : memDegR n m2 = memDegR n m := by funext x; exact hm2_arr _ (by omega)
    refine ⟨hinv2, by simp [m2, m1, hOuter], by simp [m2, m1], by simp [m2, m1, hU],
      by simp [m2, m1], by simp [m2, m1, hRow], by simp [m2, m1],
      hL, hM, hMt, hD, ⟨rankR, by rw [hM, hMt, hL, hR, hP]; exact hr⟩,
      fun v hv => by rw [hR]; exact hv,
      fun v hv => by rw [hR] at hv; exact Or.inl hv,
      fun v hv => by simp [m2, m1] at hv⟩
  obtain ⟨m3, tw, ew, htw, ⟨h3_inv, h3_out, h3_wav, h3_u, h3_ru, h3_row, h3_vr,
      h3_L, h3_M, h3_Mt, h3_D, ⟨rR3, h3_rr⟩, h3_mono, h3_new, h3_cov⟩, h3_rem⟩ :=
    exec_whileNZ c3 Inv (fun st => st rRemV) 14 (by
      intro st ⟨sinv, sOut, sWav, sU, sRemU, sRow, sVR, sL, sM, sMt, sD, ⟨srR, srr⟩, sMono, sNew, sCov⟩ hnz
      have hv_lt : st rV < n := by omega
      let curV : Fin n := ⟨st rV, hv_lt⟩
      have hbc := hasCodeAt_while_body c3
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have b3 := hasCodeAt_seq_right br1
      obtain ⟨sm, ts, rR', esm, hts, sm_inv, sm_out, sm_wav, sm_u, sm_ru, sm_row, sm_v, sm_rv,
          sm_L, sm_M, sm_Mt, sm_D, sm_rr, sm_mono, sm_new, sm_cov⟩ :=
        exec_waveLRInnerCheck (m0 := st) (v := curV) b1 sinv sOut rfl sU rfl sRow rfl rfl (by rw [sL]; exact hu_vis) srr
      let sm1 := Function.update sm rV (st rV + 1)
      have e_inc : Exec P rZ _ _ sm sm1 1 := exec_add_val b2 sm (by simp [sm_v, sm_inv.reg_One, curV])
      let sm2 := Function.update sm1 rRemV (st rRemV - 1)
      have e_dec : Exec P rZ _ _ sm1 sm2 1 := exec_sub_val b3 sm1 (by simp [sm1, sm_rv, sm_inv.reg_One])
      have sm2_inv : BaseInv n G sm2 :=
        baseInv_update_scratch (baseInv_update_scratch sm_inv (by decide) (by decide)) (by decide) (by decide)
      have sm2_arr : ∀ a, baseWork n ≤ a → sm2 a = sm a := fun a ha => by
        simp [sm2, sm1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemV),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rV)]
      have hL2 : memVisL n sm2 = memVisL n sm := by funext x; exact sm2_arr _ (by omega)
      have hR2 : memVisR n sm2 = memVisR n sm := by funext x; exact sm2_arr _ (by omega)
      have hP2 : memParR n sm2 = memParR n sm := by funext x; exact sm2_arr _ (by omega)
      have hM2 : memMatch n sm2 = memMatch n sm := by funext x; exact sm2_arr _ (by omega)
      have hMt2 : memMate n sm2 = memMate n sm := by funext x; exact sm2_arr _ (by omega)
      have hD2 : memDegR n sm2 = memDegR n sm := by funext x; exact sm2_arr _ (by omega)
      refine ⟨sm2, ts + (1 + 1), exec_seq esm (exec_seq e_inc e_dec), by omega,
        ⟨sm2_inv, by simp [sm2, sm1, sm_out], by simp [sm2, sm1, sm_wav, sWav],
         by simp [sm2, sm1, sm_u], by simp [sm2, sm1, sm_ru, sRemU], by simp [sm2, sm1, sm_row],
         by simp [sm2, sm1]; omega,
         by rw [hL2, sm_L, sL], by rw [hM2, sm_M, sM], by rw [hMt2, sm_Mt, sMt], by rw [hD2, sm_D, sD],
         ⟨rR', by rw [hM2, hMt2, hL2, hR2, hP2]; exact sm_rr⟩,
         fun v hv => by rw [hR2]; exact sm_mono v (sMono v hv),
         fun v hv => by
           rw [hR2] at hv
           rcases sm_new v hv with hst | ⟨rfl, hadj⟩
           · exact sNew v hst
           · exact Or.inr hadj,
         fun v hv hadj => by
           simp only [sm2, sm1, Function.update_of_ne (by decide : rV ≠ rRemV), Function.update_self] at hv
           rw [hR2]
           by_cases hveq : v = curV
           · subst hveq; exact sm_cov hadj
           · have hlt' : v.val < st rV := by have := Fin.val_ne_of_ne hveq; dsimp [curV] at this; omega
             exact sm_mono v (sCov v hlt' hadj)⟩,
        sm2_inv.reg_Z, by simp [sm2]; omega⟩) n m2 hInv2 (by simp [m2])
  refine ⟨m3, _, rR3, exec_seq e1 (exec_seq e2 ew), by omega, h3_inv, h3_out, h3_wav, h3_u, h3_ru, h3_row,
    h3_L, h3_M, h3_Mt, h3_D, h3_rr, h3_mono, h3_new, fun v hadj => h3_cov v (by have := v.isLt; omega) hadj⟩

private theorem exec_waveLR {P : List Instr} {base n w : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (waveLRStmt.compile rZ base))
    {m : ℕ → ℕ} {rankL rankR : Fin n → ℕ}
    (hinv : BaseInv n G m) (hOuter : m rOuter = 1)
    (hr : ReachRanks G (memMatch n m) (memMate n m) (memVisL n m) (memVisR n m)
            (memParR n m) rankL rankR w w) :
    ∃ m' t rankR', Exec P rZ base waveLRStmt m m' t ∧ t ≤ 16 * n * n + 15 * n + 10 ∧
      BaseInv n G m' ∧ m' rOuter = 1 ∧ m' rWave = m rWave ∧
      memVisL n m' = memVisL n m ∧ memMatch n m' = memMatch n m ∧
      memMate n m' = memMate n m ∧ memDegR n m' = memDegR n m ∧
      ReachRanks G (memMatch n m') (memMate n m') (memVisL n m') (memVisR n m')
        (memParR n m') rankL rankR' w (w + 1) ∧
      (∀ v : Fin n, memVisR n m v = 1 → memVisR n m' v = 1) ∧
      (∀ v : Fin n, memVisR n m' v = 1 → memVisR n m v = 1 ∨ ∃ u : Fin n, memVisL n m u = 1 ∧ G.Adj u v) ∧
      ReachClosedLR G (memVisL n m) (memVisR n m') := by
  unfold waveLRStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have c4 := hasCodeAt_seq_right r2
  let m1 := Function.update m rU 0
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 rRemU n
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1, hinv.reg_N, hinv.reg_Z])
  let m3 := Function.update m2 rRowPtr (baseAdj n)
  have e3 : Exec P rZ _ _ m2 m3 1 := exec_add_val c3 m2 (by simp [m2, m1, hinv.reg_BaseAdj, hinv.reg_Z])
  have hinv3 : BaseInv n G m3 :=
    baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch hinv
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  have hm3_arr : ∀ a, baseWork n ≤ a → m3 a = m a := fun a ha => by
    simp [m3, m2, m1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRowPtr),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemU),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rU)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rOuter = 1 ∧ st rWave = m rWave ∧
    st rU + st rRemU = n ∧ st rRowPtr = baseAdj n + st rU * n ∧
    memVisL n st = memVisL n m ∧ memMatch n st = memMatch n m ∧
    memMate n st = memMate n m ∧ memDegR n st = memDegR n m ∧
    (∃ rR, ReachRanks G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st)
             (memParR n st) rankL rR w (w + 1)) ∧
    (∀ v : Fin n, memVisR n m v = 1 → memVisR n st v = 1) ∧
    (∀ v : Fin n, memVisR n st v = 1 → memVisR n m v = 1 ∨ ∃ u : Fin n, memVisL n m u = 1 ∧ G.Adj u v) ∧
    (∀ u v : Fin n, u.val < st rU → memVisL n m u = 1 → G.Adj u v → memVisR n st v = 1)
  have hInv3 : Inv m3 := by
    have hL : memVisL n m3 = memVisL n m := by funext x; exact hm3_arr _ (by omega)
    have hR : memVisR n m3 = memVisR n m := by funext x; exact hm3_arr _ (by omega)
    have hP : memParR n m3 = memParR n m := by funext x; exact hm3_arr _ (by omega)
    have hM : memMatch n m3 = memMatch n m := by funext x; exact hm3_arr _ (by omega)
    have hMt : memMate n m3 = memMate n m := by funext x; exact hm3_arr _ (by omega)
    have hD : memDegR n m3 = memDegR n m := by funext x; exact hm3_arr _ (by omega)
    refine ⟨hinv3, by simp [m3, m2, m1, hOuter], by simp [m3, m2, m1],
      by simp [m3, m2, m1], by simp [m3, m2, m1],
      hL, hM, hMt, hD, ⟨rankR, by rw [hM, hMt, hL, hR, hP]; exact reachRanks_widen_R hr⟩,
      fun v hv => by rw [hR]; exact hv,
      fun v hv => by rw [hR] at hv; exact Or.inl hv,
      fun u _ hu => by simp [m3, m2, m1] at hu⟩
  obtain ⟨m4, tw, ew, htw, ⟨h4_inv, h4_out, h4_wav, h4_ur, _, h4_L, h4_M, h4_Mt, h4_D,
      ⟨rR4, h4_rr⟩, h4_mono, h4_new, h4_cov⟩, h4_rem⟩ :=
    exec_whileNZ c4 Inv (fun st => st rRemU) (16 * n + 12) (by
      intro st ⟨sinv, sOut, sWav, sUR, sRow, sL, sM, sMt, sD, ⟨srR, srr⟩, sMono, sNew, sCov⟩ hnz
      have hu_lt : st rU < n := by omega
      let curU : Fin n := ⟨st rU, hu_lt⟩
      have hbc := hasCodeAt_while_body c4
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have br2 := hasCodeAt_seq_right br1
      have b3 := hasCodeAt_seq_left br2; have br3 := hasCodeAt_seq_right br2
      have b4 := hasCodeAt_seq_left br3; have br4 := hasCodeAt_seq_right br3
      have b5 := hasCodeAt_seq_left br4; have b6 := hasCodeAt_seq_right br4
      let a1 := Function.update st rPtr (baseWork n + curU.val)
      have ea1 : Exec P rZ _ _ st a1 1 := exec_add_val b1 st (by rw [sinv.reg_BaseVisL])
      let a2 := Function.update a1 rVal (memVisL n m curU)
      have ea2 : Exec P rZ _ _ a1 a2 1 := exec_load_val b2 a1 (by
        simp only [a1, Function.update_self,
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + curU.val ≠ rPtr)]
        exact congrFun sL curU)
      have ha2_inv : BaseInv n G a2 :=
        baseInv_update_scratch (baseInv_update_scratch sinv (by decide) (by decide)) (by decide) (by decide)
      have ha2_arr : ∀ a, baseWork n ≤ a → a2 a = st a := fun a ha => by
        simp [a2, a1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr)]
      have ha2_L : memVisL n a2 = memVisL n m := by funext x; rw [memVisL, ha2_arr _ (by omega)]; exact congrFun sL x
      have ha2_R : memVisR n a2 = memVisR n st := by funext x; exact ha2_arr _ (by omega)
      have ha2_P : memParR n a2 = memParR n st := by funext x; exact ha2_arr _ (by omega)
      have ha2_M : memMatch n a2 = memMatch n m := by funext x; rw [memMatch, ha2_arr _ (by omega)]; exact congrFun sM x
      have ha2_Mt : memMate n a2 = memMate n m := by funext x; rw [memMate, ha2_arr _ (by omega)]; exact congrFun sMt x
      have ha2_D : memDegR n a2 = memDegR n m := by funext x; rw [memDegR, ha2_arr _ (by omega)]; exact congrFun sD x
      have hbranch : ∀ {bb}, HasCodeAt P bb ((Stmt.ifz rVal Stmt.nop waveLRInnerStmt).compile rZ bb) →
          ∃ sm ts rR', Exec P rZ bb (Stmt.ifz rVal Stmt.nop waveLRInnerStmt) a2 sm ts ∧ ts ≤ 16 * n + 7 ∧
          BaseInv n G sm ∧ sm rOuter = 1 ∧ sm rWave = m rWave ∧
          sm rU = curU.val ∧ sm rRemU = st rRemU ∧ sm rRowPtr = baseAdj n + curU.val * n ∧
          memVisL n sm = memVisL n m ∧ memMatch n sm = memMatch n m ∧
          memMate n sm = memMate n m ∧ memDegR n sm = memDegR n m ∧
          ReachRanks G (memMatch n sm) (memMate n sm) (memVisL n sm) (memVisR n sm)
            (memParR n sm) rankL rR' w (w + 1) ∧
          (∀ v : Fin n, memVisR n st v = 1 → memVisR n sm v = 1) ∧
          (∀ v : Fin n, memVisR n sm v = 1 → memVisR n st v = 1 ∨ (memVisL n m curU = 1 ∧ G.Adj curU v)) ∧
          (memVisL n m curU = 1 → ∀ v : Fin n, G.Adj curU v → memVisR n sm v = 1) := by
        intro bb hb3
        by_cases hu0 : memVisL n m curU = 0
        · refine ⟨a2, 1, srR, exec_ifz_zero hb3 (by simp [a2, hu0]) (exec_nop a2), by omega,
            ha2_inv, by simp [a2, a1, sOut], by simp [a2, a1, sWav], by simp [a2, a1, curU],
            by simp [a2, a1], by simp [a2, a1, sRow, curU],
            ha2_L, ha2_M, ha2_Mt, ha2_D,
            by rw [ha2_M, ha2_Mt, ha2_L, ha2_R, ha2_P, ← sM, ← sMt, ← sL]; exact srr,
            fun v hv => by rw [ha2_R]; exact hv,
            fun v hv => by rw [ha2_R] at hv; exact Or.inl hv,
            fun h => by omega⟩
        · have hu1 : memVisL n m curU = 1 := by have := hr.visL_le curU; omega
          obtain ⟨sm, ti, rR', ei, hti, sm_inv, sm_out, sm_wav, sm_u, sm_ru, sm_row,
              sm_L, sm_M, sm_Mt, sm_D, sm_rr, sm_mono, sm_new, sm_cov⟩ :=
            exec_waveLRInner (u := curU) (hasCodeAt_ifz_else hb3) ha2_inv (by simp [a2, a1, sOut])
              (by simp [a2, a1, curU]) (by simp [a2, a1, sRow, curU]) (by rw [ha2_L]; exact hu1)
              (by rw [ha2_M, ha2_Mt, ha2_L, ha2_R, ha2_P, ← sM, ← sMt, ← sL]; exact srr)
          refine ⟨sm, 1 + ti + 1, rR', exec_ifz_nz hb3 (by simp [a2, hu1]) ei sm_inv.reg_Z, by omega,
            sm_inv, sm_out, by rw [sm_wav]; simp [a2, a1, sWav], sm_u, by rw [sm_ru]; simp [a2, a1],
            sm_row, by rw [sm_L, ha2_L], by rw [sm_M, ha2_M], by rw [sm_Mt, ha2_Mt], by rw [sm_D, ha2_D],
            sm_rr,
            fun v hv => sm_mono v (by rw [ha2_R]; exact hv),
            fun v hv => by
              rcases sm_new v hv with h2 | hadj
              · rw [ha2_R] at h2; exact Or.inl h2
              · exact Or.inr ⟨hu1, hadj⟩,
            fun _ v hadj => sm_cov v hadj⟩
      obtain ⟨sm, ts, rR', ebr, hts, sm_inv, sm_out, sm_wav, sm_u, sm_ru, sm_row,
          sm_L, sm_M, sm_Mt, sm_D, sm_rr, sm_mono, sm_new, sm_cov⟩ := hbranch b3
      let sm1 := Function.update sm rRowPtr (baseAdj n + (curU.val + 1) * n)
      have e_row : Exec P rZ _ _ sm sm1 1 := exec_add_val b4 sm (by
        rw [sm_row, sm_inv.reg_N]; ring)
      let sm2 := Function.update sm1 rU (curU.val + 1)
      have e_inc : Exec P rZ _ _ sm1 sm2 1 := exec_add_val b5 sm1 (by simp [sm1, sm_u, sm_inv.reg_One])
      let sm3 := Function.update sm2 rRemU (st rRemU - 1)
      have e_dec : Exec P rZ _ _ sm2 sm3 1 := exec_sub_val b6 sm2 (by simp [sm2, sm1, sm_ru, sm_inv.reg_One])
      have sm3_inv : BaseInv n G sm3 :=
        baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch sm_inv
          (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
      have sm3_arr : ∀ a, baseWork n ≤ a → sm3 a = sm a := fun a ha => by
        simp [sm3, sm2, sm1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemU),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rU),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRowPtr)]
      have hL3 : memVisL n sm3 = memVisL n sm := by funext x; exact sm3_arr _ (by omega)
      have hR3 : memVisR n sm3 = memVisR n sm := by funext x; exact sm3_arr _ (by omega)
      have hP3 : memParR n sm3 = memParR n sm := by funext x; exact sm3_arr _ (by omega)
      have hM3 : memMatch n sm3 = memMatch n sm := by funext x; exact sm3_arr _ (by omega)
      have hMt3 : memMate n sm3 = memMate n sm := by funext x; exact sm3_arr _ (by omega)
      have hD3 : memDegR n sm3 = memDegR n sm := by funext x; exact sm3_arr _ (by omega)
      refine ⟨sm3, 1 + (1 + (ts + (1 + (1 + 1)))),
        exec_seq ea1 (exec_seq ea2 (exec_seq ebr (exec_seq e_row (exec_seq e_inc e_dec)))), by omega,
        ⟨sm3_inv, by simp [sm3, sm2, sm1, sm_out], by simp [sm3, sm2, sm1, sm_wav],
         by simp [sm3, sm2, sm1, curU]; omega, by simp [sm3, sm2, sm1],
         by rw [hL3, sm_L], by rw [hM3, sm_M], by rw [hMt3, sm_Mt], by rw [hD3, sm_D],
         ⟨rR', by rw [hM3, hMt3, hL3, hR3, hP3]; exact sm_rr⟩,
         fun v hv => by rw [hR3]; exact sm_mono v (sMono v hv),
         fun v hv => by
           rw [hR3] at hv
           rcases sm_new v hv with hst | ⟨hu1, hadj⟩
           · exact sNew v hst
           · exact Or.inr ⟨curU, hu1, hadj⟩,
         fun u v hu hu1 hadj => by
           simp only [sm3, sm2, Function.update_of_ne (by decide : rU ≠ rRemU), Function.update_self] at hu
           rw [hR3]
           by_cases hueq : u = curU
           · subst hueq; exact sm_cov hu1 v hadj
           · have hlt' : u.val < st rU := by have := Fin.val_ne_of_ne hueq; dsimp [curU] at this hu; omega
             exact sm_mono v (sCov u v hlt' hu1 hadj)⟩,
        sm3_inv.reg_Z, by simp [sm3]; omega⟩) n m3 hInv3 (by simp [m3, m2])
  refine ⟨m4, _, rR4, exec_seq e1 (exec_seq e2 (exec_seq e3 ew)), ?_,
    h4_inv, h4_out, h4_wav, h4_L, h4_M, h4_Mt, h4_D, h4_rr, h4_mono, h4_new,
    fun u v hu hadj => h4_cov u v (by have := u.isLt; omega) hu hadj⟩
  have : n * (16 * n + 12 + 2) + 1 = 16 * n * n + 14 * n + 1 := by ring
  omega

private theorem exec_waveRLCheck {P : List Instr} {base n w : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (waveRLCheckStmt.compile rZ base))
    {st : ℕ → ℕ} {u : Fin n} {rankL rankR : Fin n → ℕ}
    (hinv : BaseInv n G st) (hOuter : st rOuter = 1) (hU : st rU = u.val)
    (hm : MatchingInv G (memMatch n st) (memMate n st) (memDegR n st))
    (hr : ReachRanks G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st)
            (memParR n st) rankL rankR (w + 1) (w + 1)) :
    ∃ st' t rankL', Exec P rZ base waveRLCheckStmt st st' t ∧ t ≤ 16 ∧
      BaseInv n G st' ∧ st' rOuter = 1 ∧ st' rWave = st rWave ∧
      st' rU = u.val ∧ st' rRemU = st rRemU ∧
      memVisR n st' = memVisR n st ∧ memParR n st' = memParR n st ∧
      memMatch n st' = memMatch n st ∧ memMate n st' = memMate n st ∧ memDegR n st' = memDegR n st ∧
      ReachRanks G (memMatch n st') (memMate n st') (memVisL n st') (memVisR n st')
        (memParR n st') rankL' rankR (w + 1) (w + 1) ∧
      (∀ x : Fin n, memVisL n st x = 1 → memVisL n st' x = 1) ∧
      (∀ x : Fin n, memVisL n st' x = 1 → memVisL n st x = 1 ∨
        (x = u ∧ memMatch n st u = 1 ∧ ∃ hlt : memMate n st u < n, memVisR n st ⟨memMate n st u, hlt⟩ = 1)) ∧
      (memMatch n st u = 1 → ∀ hlt : memMate n st u < n, memVisR n st ⟨memMate n st u, hlt⟩ = 1 →
        memVisL n st' u = 1) := by
  unfold waveRLCheckStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  let a1 := Function.update st rPtr (baseWork n + u.val)
  have e1 : Exec P rZ _ _ st a1 1 := exec_add_val c1 st (by rw [hinv.reg_BaseVisL, hU])
  let a2 := Function.update a1 rVal (memVisL n st u)
  have e2 : Exec P rZ _ _ a1 a2 1 := exec_load_val c2 a1 (by
    simp only [a1, Function.update_self,
      Function.update_of_ne (by unfold baseWork; omega : baseWork n + u.val ≠ rPtr)]; rfl)
  have ha2_inv : BaseInv n G a2 :=
    baseInv_update_scratch (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide)
  have ha2_arr : ∀ a, baseWork n ≤ a → a2 a = st a := fun a ha => by
    simp [a2, a1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr)]
  by_cases hu0 : memVisL n st u = 0
  · have htb := hasCodeAt_ifz_then c3
    have b1 := hasCodeAt_seq_left htb; have br1 := hasCodeAt_seq_right htb
    have b2 := hasCodeAt_seq_left br1; have b3 := hasCodeAt_seq_right br1
    let a3 := Function.update a2 rPtr (baseWork n + 4 * n + u.val)
    have e3 : Exec P rZ _ _ a2 a3 1 := exec_add_val b1 a2 (by simp [a2, a1, hinv.reg_BaseMatch, hU])
    let a4 := Function.update a3 rVal (memMatch n st u)
    have e4 : Exec P rZ _ _ a3 a4 1 := exec_load_val b2 a3 (by
      simp only [a3, Function.update_self,
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + u.val ≠ rPtr)]
      exact ha2_arr _ (by omega))
    have ha4_inv : BaseInv n G a4 :=
      baseInv_update_scratch (baseInv_update_scratch ha2_inv (by decide) (by decide)) (by decide) (by decide)
    have ha4_arr : ∀ a, baseWork n ≤ a → a4 a = st a := fun a ha => by
      simp [a4, a3, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
        Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr), ha2_arr a ha]
    by_cases hmu0 : memMatch n st u = 0
    · have e_in := exec_ifz_zero b3 (by simp [a4, hmu0]) (exec_nop a4)
      have e_out := exec_ifz_zero c3 (by simp [a2, hu0]) (exec_seq e3 (exec_seq e4 e_in))
      have ha4_reg : ∀ r < 24, a4 r = st r := fun r hr => by
        simp [a4, a3, a2, a1, Function.update_of_ne (by omega : r ≠ rVal),
          Function.update_of_ne (by omega : r ≠ rPtr)]
      have hL : memVisL n a4 = memVisL n st := by funext x; exact ha4_arr _ (by omega)
      have hR : memVisR n a4 = memVisR n st := by funext x; exact ha4_arr _ (by omega)
      have hP : memParR n a4 = memParR n st := by funext x; exact ha4_arr _ (by omega)
      have hM : memMatch n a4 = memMatch n st := by funext x; exact ha4_arr _ (by omega)
      have hMt : memMate n a4 = memMate n st := by funext x; exact ha4_arr _ (by omega)
      have hD : memDegR n a4 = memDegR n st := by funext x; exact ha4_arr _ (by omega)
      refine ⟨a4, _, rankL, exec_seq e1 (exec_seq e2 e_out), by omega, ha4_inv,
        by rw [ha4_reg rOuter (by decide), hOuter], by rw [ha4_reg rWave (by decide)],
        by rw [ha4_reg rU (by decide), hU], by rw [ha4_reg rRemU (by decide)],
        hR, hP, hM, hMt, hD, by rw [hM, hMt, hL, hR, hP]; exact hr,
        fun x hx => by rw [hL]; exact hx,
        fun x hx => by rw [hL] at hx; exact Or.inl hx,
        fun h => by omega⟩
    · have hmu1 : memMatch n st u = 1 := by have := hm.matched_le u; omega
      have hlt_u : memMate n st u < n := hm.mate_lt u
      let v : Fin n := ⟨memMate n st u, hlt_u⟩
      have heb := hasCodeAt_ifz_else b3
      have d1 := hasCodeAt_seq_left heb; have dr1 := hasCodeAt_seq_right heb
      have d2 := hasCodeAt_seq_left dr1; have dr2 := hasCodeAt_seq_right dr1
      have d3 := hasCodeAt_seq_left dr2; have dr3 := hasCodeAt_seq_right dr2
      have d4 := hasCodeAt_seq_left dr3; have d5 := hasCodeAt_seq_right dr3
      let a5 := Function.update a4 rPtr (baseWork n + 3 * n + u.val)
      have e5 : Exec P rZ _ _ a4 a5 1 := exec_add_val d1 a4 (by simp [a4, a3, a2, a1, hinv.reg_BaseMate, hU])
      let a6 := Function.update a5 rV v.val
      have e6 : Exec P rZ _ _ a5 a6 1 := exec_load_val d2 a5 (by
        simp only [a5, Function.update_self,
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + u.val ≠ rPtr)]
        exact ha4_arr _ (by omega))
      let a7 := Function.update a6 rPtr (baseWork n + n + v.val)
      have e7 : Exec P rZ _ _ a6 a7 1 := exec_add_val d3 a6 (by simp [a6, a5, a4, a3, a2, a1, hinv.reg_BaseVisR])
      let a8 := Function.update a7 rVal (memVisR n st v)
      have e8 : Exec P rZ _ _ a7 a8 1 := exec_load_val d4 a7 (by
        simp only [a7, Function.update_self,
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + v.val ≠ rPtr),
          a6, Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + v.val ≠ rV),
          a5, Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + v.val ≠ rPtr)]
        exact ha4_arr _ (by omega))
      have ha8_inv : BaseInv n G a8 :=
        baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch ha4_inv
          (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
      have ha8_arr : ∀ a, baseWork n ≤ a → a8 a = st a := fun a ha => by
        simp [a8, a7, a6, a5, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rV), ha4_arr a ha]
      by_cases hv0 : memVisR n st v = 0
      · have e_in2 := exec_ifz_zero d5 (by simp [a8, hv0]) (exec_nop a8)
        have e_in1 := exec_ifz_nz b3 (by simp [a4, hmu1]) (exec_seq e5 (exec_seq e6 (exec_seq e7 (exec_seq e8 e_in2)))) ha8_inv.reg_Z
        have e_out := exec_ifz_zero c3 (by simp [a2, hu0]) (exec_seq e3 (exec_seq e4 e_in1))
        have ha8_reg : ∀ r < 16, a8 r = st r := fun r hr => by
          simp [a8, a7, a6, a5, a4, a3, a2, a1, Function.update_of_ne (by omega : r ≠ rVal),
            Function.update_of_ne (by omega : r ≠ rPtr), Function.update_of_ne (by omega : r ≠ rV)]
        have hL : memVisL n a8 = memVisL n st := by funext x; exact ha8_arr _ (by omega)
        have hR : memVisR n a8 = memVisR n st := by funext x; exact ha8_arr _ (by omega)
        have hP : memParR n a8 = memParR n st := by funext x; exact ha8_arr _ (by omega)
        have hM : memMatch n a8 = memMatch n st := by funext x; exact ha8_arr _ (by omega)
        have hMt : memMate n a8 = memMate n st := by funext x; exact ha8_arr _ (by omega)
        have hD : memDegR n a8 = memDegR n st := by funext x; exact ha8_arr _ (by omega)
        refine ⟨a8, _, rankL, exec_seq e1 (exec_seq e2 e_out), by omega, ha8_inv,
          by rw [ha8_reg rOuter (by decide), hOuter], by rw [ha8_reg rWave (by decide)],
          by rw [ha8_reg rU (by decide), hU], by rw [ha8_reg rRemU (by decide)],
          hR, hP, hM, hMt, hD, by rw [hM, hMt, hL, hR, hP]; exact hr,
          fun x hx => by rw [hL]; exact hx,
          fun x hx => by rw [hL] at hx; exact Or.inl hx,
          fun _ hlt hvv => by
            have heq : (⟨memMate n st u, hlt⟩ : Fin n) = v := rfl
            rw [heq] at hvv; omega⟩
      · have hv1 : memVisR n st v = 1 := by have := hr.visR_le v; omega
        have hgb := hasCodeAt_ifz_else d5
        have g1 := hasCodeAt_seq_left hgb; have g2 := hasCodeAt_seq_right hgb
        let a9 := Function.update a8 rPtr (baseWork n + u.val)
        have e9 : Exec P rZ _ _ a8 a9 1 := exec_add_val g1 a8 (by simp [a8, a7, a6, a5, a4, a3, a2, a1, hinv.reg_BaseVisL, hU])
        let a10 := Function.update a9 (baseWork n + u.val) 1
        have e10 : Exec P rZ _ _ a9 a10 1 := exec_store_val g2 a9 (by simp [a9]) (by simp [a9, ha8_inv.reg_One])
        have ha10_inv : BaseInv n G a10 :=
          baseInv_update (baseInv_update_scratch ha8_inv (by decide) (by decide)) (Or.inr (by omega))
        have e_in2 := exec_ifz_nz d5 (by simp [a8, hv1]) (exec_seq e9 e10) ha10_inv.reg_Z
        have e_in1 := exec_ifz_nz b3 (by simp [a4, hmu1]) (exec_seq e5 (exec_seq e6 (exec_seq e7 (exec_seq e8 e_in2)))) ha10_inv.reg_Z
        have e_out := exec_ifz_zero c3 (by simp [a2, hu0]) (exec_seq e3 (exec_seq e4 e_in1))
        have ha10_reg : ∀ r < 16, a10 r = st r := fun r hr => by
          simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
            Function.update_of_ne (by unfold baseWork; omega : r ≠ baseWork n + u.val),
            Function.update_of_ne (by omega : r ≠ rPtr),
            Function.update_of_ne (by omega : r ≠ rVal),
            Function.update_of_ne (by omega : r ≠ rV)]
        have ha10_hi : ∀ a, baseWork n + n ≤ a → a10 a = st a := fun a ha => by
          simp [a10, a9, Function.update_of_ne (by have := u.isLt; omega : a ≠ baseWork n + u.val),
            Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr), ha8_arr a (by omega)]
        have hL : memVisL n a10 = Function.update (memVisL n st) u 1 := by
          funext x; simp only [memVisL, a10]
          by_cases hxu : x = u
          · subst hxu; simp
          · have hne : baseWork n + x.val ≠ baseWork n + u.val := by have := Fin.val_ne_of_ne hxu; omega
            rw [Function.update_of_ne hne, Function.update_of_ne hxu]
            simp only [a9, Function.update_of_ne (by unfold baseWork; omega : baseWork n + x.val ≠ rPtr)]
            exact ha8_arr _ (by omega)
        have hR : memVisR n a10 = memVisR n st := by funext x; exact ha10_hi _ (by omega)
        have hP : memParR n a10 = memParR n st := by funext x; exact ha10_hi _ (by omega)
        have hM : memMatch n a10 = memMatch n st := by funext x; exact ha10_hi _ (by omega)
        have hMt : memMate n a10 = memMate n st := by funext x; exact ha10_hi _ (by omega)
        have hD : memDegR n a10 = memDegR n st := by funext x; exact ha10_hi _ (by omega)
        refine ⟨a10, _, Function.update rankL u (w + 1), exec_seq e1 (exec_seq e2 e_out), by omega, ha10_inv,
          by rw [ha10_reg rOuter (by decide), hOuter], by rw [ha10_reg rWave (by decide)],
          by rw [ha10_reg rU (by decide), hU], by rw [ha10_reg rRemU (by decide)],
          hR, hP, hM, hMt, hD, ?_, ?_, ?_, fun _ _ _ => by rw [hL]; simp⟩
        · rw [hM, hMt, hL, hR, hP]
          exact reachRanks_stepRL hr hu0 hmu1 hlt_u hv1
        · intro x hx; rw [hL]
          by_cases hxu : x = u
          · subst hxu; simp
          · simp [Function.update_of_ne hxu, hx]
        · intro x hx; rw [hL] at hx
          by_cases hxu : x = u
          · exact Or.inr ⟨hxu, hmu1, hlt_u, hv1⟩
          · left; simpa [Function.update_of_ne hxu] using hx
  · have hu1 : memVisL n st u = 1 := by have := hr.visL_le u; omega
    have e_out := exec_ifz_nz c3 (by simp [a2, hu1]) (exec_nop a2) ha2_inv.reg_Z
    have ha2_reg : ∀ r < 16, a2 r = st r := fun r hr => by
      simp [a2, a1, Function.update_of_ne (by omega : r ≠ rVal),
        Function.update_of_ne (by omega : r ≠ rPtr)]
    have hL : memVisL n a2 = memVisL n st := by funext x; exact ha2_arr _ (by omega)
    have hR : memVisR n a2 = memVisR n st := by funext x; exact ha2_arr _ (by omega)
    have hP : memParR n a2 = memParR n st := by funext x; exact ha2_arr _ (by omega)
    have hM : memMatch n a2 = memMatch n st := by funext x; exact ha2_arr _ (by omega)
    have hMt : memMate n a2 = memMate n st := by funext x; exact ha2_arr _ (by omega)
    have hD : memDegR n a2 = memDegR n st := by funext x; exact ha2_arr _ (by omega)
    refine ⟨a2, _, rankL, exec_seq e1 (exec_seq e2 e_out), by omega, ha2_inv,
      by rw [ha2_reg rOuter (by decide), hOuter], by rw [ha2_reg rWave (by decide)],
      by rw [ha2_reg rU (by decide), hU], by rw [ha2_reg rRemU (by decide)],
      hR, hP, hM, hMt, hD, by rw [hM, hMt, hL, hR, hP]; exact hr,
      fun x hx => by rw [hL]; exact hx,
      fun x hx => by rw [hL] at hx; exact Or.inl hx,
      fun _ _ _ => by rw [hL]; exact hu1⟩

private theorem exec_waveRL {P : List Instr} {base n w : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (waveRLStmt.compile rZ base))
    {m : ℕ → ℕ} {rankL rankR : Fin n → ℕ}
    (hinv : BaseInv n G m) (hOuter : m rOuter = 1)
    (hm : MatchingInv G (memMatch n m) (memMate n m) (memDegR n m))
    (hr : ReachRanks G (memMatch n m) (memMate n m) (memVisL n m) (memVisR n m)
            (memParR n m) rankL rankR w (w + 1)) :
    ∃ m' t rankL', Exec P rZ base waveRLStmt m m' t ∧ t ≤ 22 * n + 6 ∧
      BaseInv n G m' ∧ m' rOuter = 1 ∧ m' rWave = m rWave ∧
      memVisR n m' = memVisR n m ∧ memParR n m' = memParR n m ∧
      memMatch n m' = memMatch n m ∧ memMate n m' = memMate n m ∧ memDegR n m' = memDegR n m ∧
      ReachRanks G (memMatch n m') (memMate n m') (memVisL n m') (memVisR n m')
        (memParR n m') rankL' rankR (w + 1) (w + 1) ∧
      (∀ u : Fin n, memVisL n m u = 1 → memVisL n m' u = 1) ∧
      (∀ u : Fin n, memVisL n m' u = 1 → memVisL n m u = 1 ∨
        (memMatch n m u = 1 ∧ ∃ hlt : memMate n m u < n, memVisR n m ⟨memMate n m u, hlt⟩ = 1)) ∧
      ReachClosedRL (memMatch n m) (memMate n m) (memVisL n m') (memVisR n m) := by
  unfold waveRLStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  let m1 := Function.update m rU 0
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 rRemU n
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1, hinv.reg_N, hinv.reg_Z])
  have hinv2 : BaseInv n G m2 :=
    baseInv_update_scratch (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide)
  have hm2_arr : ∀ a, baseWork n ≤ a → m2 a = m a := fun a ha => by
    simp [m2, m1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemU),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rU)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rOuter = 1 ∧ st rWave = m rWave ∧ st rU + st rRemU = n ∧
    memVisR n st = memVisR n m ∧ memParR n st = memParR n m ∧
    memMatch n st = memMatch n m ∧ memMate n st = memMate n m ∧ memDegR n st = memDegR n m ∧
    (∃ rL, ReachRanks G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st)
             (memParR n st) rL rankR (w + 1) (w + 1)) ∧
    (∀ u : Fin n, memVisL n m u = 1 → memVisL n st u = 1) ∧
    (∀ u : Fin n, memVisL n st u = 1 → memVisL n m u = 1 ∨
      (memMatch n m u = 1 ∧ ∃ hlt : memMate n m u < n, memVisR n m ⟨memMate n m u, hlt⟩ = 1)) ∧
    (∀ u : Fin n, u.val < st rU → memMatch n m u = 1 → ∀ hlt : memMate n m u < n,
      memVisR n m ⟨memMate n m u, hlt⟩ = 1 → memVisL n st u = 1)
  have hInv2 : Inv m2 := by
    have hL : memVisL n m2 = memVisL n m := by funext x; exact hm2_arr _ (by omega)
    have hR : memVisR n m2 = memVisR n m := by funext x; exact hm2_arr _ (by omega)
    have hP : memParR n m2 = memParR n m := by funext x; exact hm2_arr _ (by omega)
    have hM : memMatch n m2 = memMatch n m := by funext x; exact hm2_arr _ (by omega)
    have hMt : memMate n m2 = memMate n m := by funext x; exact hm2_arr _ (by omega)
    have hD : memDegR n m2 = memDegR n m := by funext x; exact hm2_arr _ (by omega)
    refine ⟨hinv2, by simp [m2, m1, hOuter], by simp [m2, m1], by simp [m2, m1],
      hR, hP, hM, hMt, hD, ⟨rankL, by rw [hM, hMt, hL, hR, hP]; exact reachRanks_widen_L hr⟩,
      fun u hu => by rw [hL]; exact hu,
      fun u hu => by rw [hL] at hu; exact Or.inl hu,
      fun u hu => by simp [m2, m1] at hu⟩
  obtain ⟨m3, tw, ew, htw, ⟨h3_inv, h3_out, h3_wav, h3_ur, h3_R, h3_P, h3_M, h3_Mt, h3_D,
      ⟨rL3, h3_rr⟩, h3_mono, h3_new, h3_cov⟩, h3_rem⟩ :=
    exec_whileNZ c3 Inv (fun st => st rRemU) 18 (by
      intro st ⟨sinv, sOut, sWav, sUR, sR, sP, sM, sMt, sD, ⟨srL, srr⟩, sMono, sNew, sCov⟩ hnz
      have hu_lt : st rU < n := by omega
      let curU : Fin n := ⟨st rU, hu_lt⟩
      have hbc := hasCodeAt_while_body c3
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have b3 := hasCodeAt_seq_right br1
      obtain ⟨sm, ts, rL', esm, hts, sm_inv, sm_out, sm_wav, sm_u, sm_ru,
          sm_R, sm_P, sm_M, sm_Mt, sm_D, sm_rr, sm_mono, sm_new, sm_cov⟩ :=
        exec_waveRLCheck (u := curU) b1 sinv sOut rfl (by rw [sM, sMt, sD]; exact hm) srr
      let sm1 := Function.update sm rU (st rU + 1)
      have e_inc : Exec P rZ _ _ sm sm1 1 := exec_add_val b2 sm (by simp [sm_u, sm_inv.reg_One, curU])
      let sm2 := Function.update sm1 rRemU (st rRemU - 1)
      have e_dec : Exec P rZ _ _ sm1 sm2 1 := exec_sub_val b3 sm1 (by simp [sm1, sm_ru, sm_inv.reg_One])
      have sm2_inv : BaseInv n G sm2 :=
        baseInv_update_scratch (baseInv_update_scratch sm_inv (by decide) (by decide)) (by decide) (by decide)
      have sm2_arr : ∀ a, baseWork n ≤ a → sm2 a = sm a := fun a ha => by
        simp [sm2, sm1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemU),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rU)]
      have hL2 : memVisL n sm2 = memVisL n sm := by funext x; exact sm2_arr _ (by omega)
      have hR2 : memVisR n sm2 = memVisR n sm := by funext x; exact sm2_arr _ (by omega)
      have hP2 : memParR n sm2 = memParR n sm := by funext x; exact sm2_arr _ (by omega)
      have hM2 : memMatch n sm2 = memMatch n sm := by funext x; exact sm2_arr _ (by omega)
      have hMt2 : memMate n sm2 = memMate n sm := by funext x; exact sm2_arr _ (by omega)
      have hD2 : memDegR n sm2 = memDegR n sm := by funext x; exact sm2_arr _ (by omega)
      refine ⟨sm2, ts + (1 + 1), exec_seq esm (exec_seq e_inc e_dec), by omega,
        ⟨sm2_inv, by simp [sm2, sm1, sm_out], by simp [sm2, sm1, sm_wav, sWav],
         by simp [sm2, sm1]; omega,
         by rw [hR2, sm_R, sR], by rw [hP2, sm_P, sP], by rw [hM2, sm_M, sM],
         by rw [hMt2, sm_Mt, sMt], by rw [hD2, sm_D, sD],
         ⟨rL', by rw [hM2, hMt2, hL2, hR2, hP2]; exact sm_rr⟩,
         fun u hu => by rw [hL2]; exact sm_mono u (sMono u hu),
         fun u hu => by
           rw [hL2] at hu
           rcases sm_new u hu with hst | ⟨rfl, hmu, hlt, hrv⟩
           · exact sNew u hst
           · rw [sM] at hmu
             have hlt' : memMate n m curU < n := by rw [← sMt]; exact hlt
             have hfin : (⟨memMate n st curU, hlt⟩ : Fin n) = ⟨memMate n m curU, hlt'⟩ :=
               Fin.ext (congrFun sMt curU)
             rw [hfin, sR] at hrv
             exact Or.inr ⟨hmu, hlt', hrv⟩,
         fun u hu hmu hlt hrv => by
           simp only [sm2, sm1, Function.update_of_ne (by decide : rU ≠ rRemU), Function.update_self] at hu
           rw [hL2]
           by_cases hueq : u = curU
           · subst hueq
             have hmu' : memMatch n st curU = 1 := by rw [sM]; exact hmu
             have hlt' : memMate n st curU < n := by rw [sMt]; exact hlt
             have hfin : (⟨memMate n m curU, hlt⟩ : Fin n) = ⟨memMate n st curU, hlt'⟩ :=
               Fin.ext (congrFun sMt curU).symm
             have hrv' : memVisR n st ⟨memMate n st curU, hlt'⟩ = 1 := by
               rw [sR, ← hfin]; exact hrv
             exact sm_cov hmu' hlt' hrv'
           · have hlt' : u.val < st rU := by have := Fin.val_ne_of_ne hueq; dsimp [curU] at this; omega
             exact sm_mono u (sCov u hlt' hmu hlt hrv)⟩,
        sm2_inv.reg_Z, by simp [sm2]; omega⟩) n m2 hInv2 (by simp [m2])
  refine ⟨m3, _, rL3, exec_seq e1 (exec_seq e2 ew), by omega, h3_inv, h3_out, h3_wav,
    h3_R, h3_P, h3_M, h3_Mt, h3_D, h3_rr, h3_mono, h3_new,
    fun u hmu hlt hrv => h3_cov u (by have := u.isLt; omega) hmu hlt hrv⟩

private theorem exec_bfsWaves {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (bfsWavesStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : BaseInv n G m) (hOuter : m rOuter = 1)
    (hm : MatchingInv G (memMatch n m) (memMate n m) (memDegR n m)) :
    ∃ m' t rankL rankR, Exec P rZ base bfsWavesStmt m m' t ∧
      t ≤ (n + 1) * (16 * n * n + 40 * n + 25) + 12 * n + 15 ∧
      BaseInv n G m' ∧ m' rOuter = 1 ∧
      memMatch n m' = memMatch n m ∧ memMate n m' = memMate n m ∧ memDegR n m' = memDegR n m ∧
      ReachRanks G (memMatch n m') (memMate n m') (memVisL n m') (memVisR n m')
        (memParR n m') rankL rankR (n + 1) (n + 1) ∧
      ReachDone G (memMatch n m') (memMate n m') (memVisL n m') (memVisR n m') := by
  unfold bfsWavesStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  obtain ⟨m1, t1, e1, ht1, h1_inv, h1_out, h1_L, h1_R, h1_hi⟩ := exec_resetVis c1 hinv hOuter
  let m2 := Function.update m1 rWave (n + 1)
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by rw [h1_inv.reg_N, h1_inv.reg_One])
  have h2_inv : BaseInv n G m2 := baseInv_update_scratch h1_inv (by decide) (by decide)
  have hm2_arr : ∀ a, baseWork n ≤ a → m2 a = m1 a := fun a ha => by
    simp [m2, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rWave)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rOuter = 1 ∧ st rWave ≤ n + 1 ∧
    memMatch n st = memMatch n m ∧ memMate n st = memMate n m ∧ memDegR n st = memDegR n m ∧
    let w := n + 1 - st rWave
    (∃ rL rR, ReachRanks G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st)
                (memParR n st) rL rR w w) ∧
    ReachClosedRL (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st) ∧
    (ReachDone G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st) ∨
      w ≤ (Finset.univ.filter (fun v : Fin n => memVisR n st v = 1)).card)
  have hInv2 : Inv m2 := by
    have hL : memVisL n m2 = fun u => 1 - memMatch n m u := by
      funext u; rw [memVisL, hm2_arr _ (by omega)]; exact congrFun h1_L u
    have hR : memVisR n m2 = fun _ => 0 := by
      funext u; rw [memVisR, hm2_arr _ (by omega)]; exact congrFun h1_R u
    have hM : memMatch n m2 = memMatch n m := by
      funext u; rw [memMatch, hm2_arr _ (by omega)]; exact h1_hi _ (by omega)
    have hMt : memMate n m2 = memMate n m := by
      funext u; rw [memMate, hm2_arr _ (by omega)]; exact h1_hi _ (by omega)
    have hD : memDegR n m2 = memDegR n m := by
      funext u; rw [memDegR, hm2_arr _ (by omega)]; exact h1_hi _ (by omega)
    have ⟨hinit_rr, hinit_rl⟩ := reachRanks_init G hm (memParR n m2)
    refine ⟨h2_inv, by simp [m2, h1_out], by simp [m2], hM, hMt, hD, ?_, ?_, Or.inr (by simp [m2])⟩
    · simp only [m2, Function.update_self, Nat.sub_self]
      rw [hM, hMt, hL, hR]
      exact ⟨fun _ => 0, fun _ => 0, hinit_rr⟩
    · rw [hM, hMt, hL, hR]; exact hinit_rl
  obtain ⟨m3, tw, ew, htw, ⟨h3_inv, h3_out, _, h3_M, h3_Mt, h3_D, ⟨rL3, rR3, h3_rr⟩, _, h3_prog⟩, h3_wav⟩ :=
    exec_whileNZ c3 Inv (fun st => st rWave) (16 * n * n + 40 * n + 20) (by
      intro st ⟨sinv, sOut, sWle, sM, sMt, sD, ⟨srL, srR, srr⟩, sRL, sProg⟩ hnz
      set w := n + 1 - st rWave
      have hbc := hasCodeAt_while_body c3
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have b3 := hasCodeAt_seq_right br1
      obtain ⟨sm1, tlr, rR1, elr, htlr, sm1_inv, sm1_out, sm1_wav, sm1_L, sm1_M, sm1_Mt, sm1_D,
          sm1_rr, sm1_Rmono, sm1_Rnew, sm1_LR⟩ :=
        exec_waveLR b1 sinv sOut srr
      obtain ⟨sm2, trl, rL2, erl, htrl, sm2_inv, sm2_out, sm2_wav, sm2_R, sm2_P, sm2_M, sm2_Mt, sm2_D,
          sm2_rr, sm2_Lmono, sm2_Lnew, sm2_RL⟩ :=
        exec_waveRL b2 sm1_inv sm1_out (by rw [sm1_M, sm1_Mt, sm1_D, sM, sMt, sD]; exact hm) sm1_rr
      let sm3 := Function.update sm2 rWave (st rWave - 1)
      have e_dec : Exec P rZ _ _ sm2 sm3 1 := exec_sub_val b3 sm2 (by rw [sm2_wav, sm1_wav, sm2_inv.reg_One])
      have sm3_inv : BaseInv n G sm3 := baseInv_update_scratch sm2_inv (by decide) (by decide)
      have sm3_arr : ∀ a, baseWork n ≤ a → sm3 a = sm2 a := fun a ha => by
        simp [sm3, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rWave)]
      have hL3 : memVisL n sm3 = memVisL n sm2 := by funext x; exact sm3_arr _ (by omega)
      have hR3 : memVisR n sm3 = memVisR n sm2 := by funext x; exact sm3_arr _ (by omega)
      have hP3 : memParR n sm3 = memParR n sm2 := by funext x; exact sm3_arr _ (by omega)
      have hM3 : memMatch n sm3 = memMatch n st := by funext x; rw [memMatch, sm3_arr _ (by omega)]; exact (congrFun sm2_M x).trans (congrFun sm1_M x)
      have hMt3 : memMate n sm3 = memMate n st := by funext x; rw [memMate, sm3_arr _ (by omega)]; exact (congrFun sm2_Mt x).trans (congrFun sm1_Mt x)
      have hD3 : memDegR n sm3 = memDegR n st := by funext x; rw [memDegR, sm3_arr _ (by omega)]; exact (congrFun sm2_D x).trans (congrFun sm1_D x)
      have hw_eq : n + 1 - sm3 rWave = w + 1 := by simp [sm3, w]; omega
      have hprog' : ReachDone G (memMatch n st) (memMate n st) (memVisL n sm2) (memVisR n sm1) ∨
          w + 1 ≤ (Finset.univ.filter (fun v : Fin n => memVisR n sm1 v = 1)).card := by
        have hsm2_Lnew' : ∀ u, memVisL n sm2 u = 1 → memVisL n st u = 1 ∨
            (memMatch n st u = 1 ∧ ∃ hm : memMate n st u < n, memVisR n sm1 ⟨memMate n st u, hm⟩ = 1) := by
          intro u hu
          rw [← sm1_L, ← sm1_M, ← sm1_Mt]
          exact sm2_Lnew u hu
        have hsm2_RL' : ReachClosedRL (memMatch n st) (memMate n st) (memVisL n sm2) (memVisR n sm1) := by
          rw [← sm1_M, ← sm1_Mt]; exact sm2_RL
        exact wave_progress srr.visR_le sm1_rr.visR_le srr.visL_le sm2_rr.visL_le
          sRL sProg sm1_Rmono sm1_Rnew sm1_LR (fun u hu => sm2_Lmono u (by rw [sm1_L]; exact hu))
          hsm2_Lnew' hsm2_RL'
      refine ⟨sm3, tlr + (trl + 1), exec_seq elr (exec_seq erl e_dec), by omega,
        ⟨sm3_inv, by simp [sm3, sm2_out], by simp [sm3]; omega,
         by rw [hM3, sM], by rw [hMt3, sMt], by rw [hD3, sD],
         ?_, ?_, ?_⟩,
        sm3_inv.reg_Z, by simp [sm3]; omega⟩
      · rw [hw_eq, hM3, hMt3, hL3, hR3, hP3, ← sm1_M, ← sm2_M, ← sm1_Mt, ← sm2_Mt]
        exact ⟨rL2, rR1, sm2_rr⟩
      · rw [hM3, hMt3, hL3, hR3, sm2_R, ← sm1_M, ← sm1_Mt]; exact sm2_RL
      · rw [hw_eq, hM3, hMt3, hL3, hR3, sm2_R]; exact hprog')
      (n + 1) m2 hInv2 (by simp [m2])
  simp only [h3_wav, Nat.sub_zero] at h3_rr h3_prog
  refine ⟨m3, _, rL3, rR3, exec_seq e1 (exec_seq e2 ew), ?_, h3_inv, h3_out, h3_M, h3_Mt, h3_D,
    h3_rr, reachDone_of_waves_ge h3_prog⟩
  have hmul : (n + 1) * (16 * n * n + 40 * n + 20 + 2) ≤ (n + 1) * (16 * n * n + 40 * n + 25) :=
    Nat.mul_le_mul_left (n + 1) (by omega)
  omega

/-! #### 3. Find Unsaturated Target & Backtracking Augmentation (`findTargetStmt`, `augmentStmt`) -/

private theorem exec_findTargetCheck {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (findTargetCheckStmt.compile rZ base))
    {m st : ℕ → ℕ} {v : Fin n}
    (hinv : BaseInv n G st) (hOuter : st rOuter = 1) (hV : st rV = v.val)
    (hArr : ∀ a, baseWork n ≤ a → st a = m a)
    (hVisR_le : ∀ x : Fin n, memVisR n m x ≤ 1)
    (hDeg_le : ∀ x : Fin n, memDegR n m x ≤ 5)
    (hRes : (st rFound = 0 ∧ ∀ x : Fin n, x.val < v.val → memVisR n m x = 1 → memDegR n m x = 5) ∨
      (st rFound = 1 ∧ ∃ vT : Fin n, st rTarget = vT.val ∧ memVisR n m vT = 1 ∧ memDegR n m vT < 5)) :
    ∃ st' t, Exec P rZ base findTargetCheckStmt st st' t ∧ t ≤ 14 ∧
      BaseInv n G st' ∧ st' rOuter = 1 ∧ st' rV = v.val ∧ st' rRemV = st rRemV ∧
      (∀ a, baseWork n ≤ a → st' a = m a) ∧
      ((st' rFound = 0 ∧ ∀ x : Fin n, x.val < v.val + 1 → memVisR n m x = 1 → memDegR n m x = 5) ∨
       (st' rFound = 1 ∧ ∃ vT : Fin n, st' rTarget = vT.val ∧ memVisR n m vT = 1 ∧ memDegR n m vT < 5)) := by
  unfold findTargetCheckStmt seqList at hc ⊢
  rcases hRes with ⟨hf0, hprev⟩ | ⟨hf1, vT, hvT_eq, hvT_vis, hvT_deg⟩
  · have htb := hasCodeAt_ifz_then hc
    have c1 := hasCodeAt_seq_left htb; have r1 := hasCodeAt_seq_right htb
    have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
    let a1 := Function.update st rPtr (baseWork n + n + v.val)
    have e1 : Exec P rZ _ _ st a1 1 := exec_add_val c1 st (by rw [hinv.reg_BaseVisR, hV])
    let a2 := Function.update a1 rVal (memVisR n m v)
    have e2 : Exec P rZ _ _ a1 a2 1 := exec_load_val c2 a1 (by
      simp only [a1, Function.update_self,
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + v.val ≠ rPtr)]
      exact hArr _ (by omega))
    have ha2_inv : BaseInv n G a2 :=
      baseInv_update_scratch (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide)
    have ha2_arr : ∀ a, baseWork n ≤ a → a2 a = m a := fun a ha => by
      simp [a2, a1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
        Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr), hArr a ha]
    by_cases hvis0 : memVisR n m v = 0
    · have e_in := exec_ifz_zero c3 (by simp [a2, hvis0]) (exec_nop a2)
      have e_out := exec_ifz_zero hc hf0 (exec_seq e1 (exec_seq e2 e_in))
      refine ⟨a2, _, e_out, by omega, ha2_inv, by simp [a2, a1, hOuter], by simp [a2, a1, hV],
        by simp [a2, a1], ha2_arr, Or.inl ⟨by simp [a2, a1, hf0], fun x hx hxv => by
          by_cases hlt : x.val < v.val
          · exact hprev x hlt hxv
          · have hxeq : x = v := Fin.ext (by omega)
            rw [hxeq] at hxv; omega⟩⟩
    · have hvis1 : memVisR n m v = 1 := by have := hVisR_le v; omega
      have heb := hasCodeAt_ifz_else c3
      have b1 := hasCodeAt_seq_left heb; have br1 := hasCodeAt_seq_right heb
      have b2 := hasCodeAt_seq_left br1; have br2 := hasCodeAt_seq_right br1
      have b3 := hasCodeAt_seq_left br2; have b4 := hasCodeAt_seq_right br2
      let a3 := Function.update a2 rPtr (baseWork n + 5 * n + v.val)
      have e3 : Exec P rZ _ _ a2 a3 1 := exec_add_val b1 a2 (by simp [a2, a1, hinv.reg_BaseDegR, hV])
      let a4 := Function.update a3 rVal (memDegR n m v)
      have e4 : Exec P rZ _ _ a3 a4 1 := exec_load_val b2 a3 (by
        simp only [a3, Function.update_self,
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + 5 * n + v.val ≠ rPtr)]
        exact ha2_arr _ (by omega))
      let a5 := Function.update a4 rTmp (5 - memDegR n m v)
      have e5 : Exec P rZ _ _ a4 a5 1 := exec_sub_val b3 a4 (by simp [a4, a3, a2, a1, hinv.reg_Five])
      have ha5_inv : BaseInv n G a5 :=
        baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch ha2_inv
          (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
      have ha5_arr : ∀ a, baseWork n ≤ a → a5 a = m a := fun a ha => by
        simp [a5, a4, a3, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rTmp),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr), ha2_arr a ha]
      by_cases hdeg5 : memDegR n m v = 5
      · have e_in2 := exec_ifz_zero b4 (by simp [a5, hdeg5]) (exec_nop a5)
        have e_in1 := exec_ifz_nz c3 (by simp [a2, hvis1]) (exec_seq e3 (exec_seq e4 (exec_seq e5 e_in2))) ha5_inv.reg_Z
        have e_out := exec_ifz_zero hc hf0 (exec_seq e1 (exec_seq e2 e_in1))
        refine ⟨a5, _, e_out, by omega, ha5_inv, by simp [a5, a4, a3, a2, a1, hOuter],
          by simp [a5, a4, a3, a2, a1, hV], by simp [a5, a4, a3, a2, a1], ha5_arr,
          Or.inl ⟨by simp [a5, a4, a3, a2, a1, hf0], fun x hx hxv => by
            by_cases hlt : x.val < v.val
            · exact hprev x hlt hxv
            · have hxeq : x = v := Fin.ext (by omega)
              rw [hxeq]; exact hdeg5⟩⟩
      · have hdeg_lt : memDegR n m v < 5 := by have := hDeg_le v; omega
        have hgb := hasCodeAt_ifz_else b4
        have g1 := hasCodeAt_seq_left hgb; have g2 := hasCodeAt_seq_right hgb
        let a6 := Function.update a5 rFound 1
        have e6 : Exec P rZ _ _ a5 a6 1 := exec_const g1 a5
        let a7 := Function.update a6 rTarget v.val
        have e7 : Exec P rZ _ _ a6 a7 1 := exec_add_val g2 a6 (by simp [a6, a5, a4, a3, a2, a1, hV, hinv.reg_Z])
        have ha7_inv : BaseInv n G a7 :=
          baseInv_update_scratch (baseInv_update_scratch ha5_inv (by decide) (by decide)) (by decide) (by decide)
        have ha7_arr : ∀ a, baseWork n ≤ a → a7 a = m a := fun a ha => by
          simp [a7, a6, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rTarget),
            Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rFound), ha5_arr a ha]
        have e_in2 := exec_ifz_nz b4 (by simp [a5]; omega) (exec_seq e6 e7) ha7_inv.reg_Z
        have e_in1 := exec_ifz_nz c3 (by simp [a2, hvis1]) (exec_seq e3 (exec_seq e4 (exec_seq e5 e_in2))) ha7_inv.reg_Z
        have e_out := exec_ifz_zero hc hf0 (exec_seq e1 (exec_seq e2 e_in1))
        refine ⟨a7, _, e_out, by omega, ha7_inv, by simp [a7, a6, a5, a4, a3, a2, a1, hOuter],
          by simp [a7, a6, a5, a4, a3, a2, a1, hV], by simp [a7, a6, a5, a4, a3, a2, a1], ha7_arr,
          Or.inr ⟨by simp [a7, a6], v, by simp [a7], hvis1, hdeg_lt⟩⟩
  · have e_out := exec_ifz_nz hc (by omega) (exec_nop st) hinv.reg_Z
    exact ⟨st, _, e_out, by omega, hinv, hOuter, hV, rfl, hArr,
      Or.inr ⟨hf1, vT, hvT_eq, hvT_vis, hvT_deg⟩⟩

private theorem exec_findTarget {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (findTargetStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : BaseInv n G m) (hOuter : m rOuter = 1)
    (hVisR_le : ∀ x : Fin n, memVisR n m x ≤ 1)
    (hDeg_le : ∀ x : Fin n, memDegR n m x ≤ 5) :
    ∃ m' t, Exec P rZ base findTargetStmt m m' t ∧ t ≤ 18 * n + 8 ∧
      BaseInv n G m' ∧ m' rOuter = 1 ∧ (∀ a, baseWork n ≤ a → m' a = m a) ∧
      ((m' rFound = 0 ∧ ∀ x : Fin n, memVisR n m x = 1 → memDegR n m x = 5) ∨
       (m' rFound = 1 ∧ ∃ vT : Fin n, m' rTarget = vT.val ∧ memVisR n m vT = 1 ∧ memDegR n m vT < 5)) := by
  unfold findTargetStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have c4 := hasCodeAt_seq_right r2
  let m1 := Function.update m rFound 0
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 rV 0
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_const c2 m1
  let m3 := Function.update m2 rRemV n
  have e3 : Exec P rZ _ _ m2 m3 1 := exec_add_val c3 m2 (by simp [m2, m1, hinv.reg_N, hinv.reg_Z])
  have hinv3 : BaseInv n G m3 :=
    baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch hinv
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rOuter = 1 ∧ st rV + st rRemV = n ∧
    (∀ a, baseWork n ≤ a → st a = m a) ∧
    ((st rFound = 0 ∧ ∀ x : Fin n, x.val < st rV → memVisR n m x = 1 → memDegR n m x = 5) ∨
     (st rFound = 1 ∧ ∃ vT : Fin n, st rTarget = vT.val ∧ memVisR n m vT = 1 ∧ memDegR n m vT < 5))
  have hInv3 : Inv m3 := ⟨hinv3, by simp [m3, m2, m1, hOuter], by simp [m3, m2, m1],
    fun a ha => by
      simp [m3, m2, m1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemV),
        Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rV),
        Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rFound)],
    Or.inl ⟨by simp [m3, m2, m1], fun x hx => by simp [m3, m2] at hx⟩⟩
  obtain ⟨m4, tw, ew, htw, ⟨h4_inv, h4_out, h4_vr, h4_arr, h4_res⟩, h4_rem⟩ :=
    exec_whileNZ c4 Inv (fun st => st rRemV) 16 (by
      intro st ⟨sinv, sOut, sVR, sArr, sRes⟩ hnz
      have hv_lt : st rV < n := by omega
      let curV : Fin n := ⟨st rV, hv_lt⟩
      have hbc := hasCodeAt_while_body c4
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have b3 := hasCodeAt_seq_right br1
      obtain ⟨sm, ts, esm, hts, sm_inv, sm_out, sm_v, sm_rv, sm_arr, sm_res⟩ :=
        exec_findTargetCheck (v := curV) b1 sinv sOut rfl sArr hVisR_le hDeg_le sRes
      let sm1 := Function.update sm rV (st rV + 1)
      have e_inc : Exec P rZ _ _ sm sm1 1 := exec_add_val b2 sm (by simp [sm_v, sm_inv.reg_One, curV])
      let sm2 := Function.update sm1 rRemV (st rRemV - 1)
      have e_dec : Exec P rZ _ _ sm1 sm2 1 := exec_sub_val b3 sm1 (by simp [sm1, sm_rv, sm_inv.reg_One])
      have sm2_inv : BaseInv n G sm2 :=
        baseInv_update_scratch (baseInv_update_scratch sm_inv (by decide) (by decide)) (by decide) (by decide)
      refine ⟨sm2, ts + (1 + 1), exec_seq esm (exec_seq e_inc e_dec), by omega,
        ⟨sm2_inv, by simp [sm2, sm1, sm_out], by simp [sm2, sm1]; omega,
         fun a ha => by
           simp [sm2, sm1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemV),
             Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rV), sm_arr a ha],
         ?_⟩,
        sm2_inv.reg_Z, by simp [sm2]; omega⟩
      rcases sm_res with ⟨hf0, hall⟩ | ⟨hf1, vT, hvT_eq, hvT_vis, hvT_deg⟩
      · refine Or.inl ⟨by simp [sm2, sm1, hf0], fun x hx => hall x ?_⟩
        simp only [sm2, sm1, Function.update_of_ne (by decide : rV ≠ rRemV), Function.update_self] at hx
        exact hx
      · exact Or.inr ⟨by simp [sm2, sm1, hf1], vT, by simp [sm2, sm1, hvT_eq], hvT_vis, hvT_deg⟩)
      n m3 hInv3 (by simp [m3])
  refine ⟨m4, _, exec_seq e1 (exec_seq e2 (exec_seq e3 ew)), by omega, h4_inv, h4_out, h4_arr, ?_⟩
  rcases h4_res with ⟨hf0, hall⟩ | hr
  · exact Or.inl ⟨hf0, fun x => hall x (by have := x.isLt; omega)⟩
  · exact Or.inr hr

private theorem exec_augmentStep {P : List Instr} {base n w : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (augmentStepStmt.compile rZ base))
    {m0 st : ℕ → ℕ} {rankL rankR : Fin n → ℕ} {curV : Fin n}
    (hinv : BaseInv n G st) (hOuter : st rOuter = 1) (hTarget : st rTarget = curV.val)
    (hFound : st rFound = 1)
    (hVisL : memVisL n st = memVisL n m0) (hVisR : memVisR n st = memVisR n m0)
    (hParR : memParR n st = memParR n m0)
    (hr : ReachRanks G (memMatch n m0) (memMate n m0) (memVisL n m0) (memVisR n m0)
            (memParR n m0) rankL rankR w w)
    (ha : AugInv G (memMatch n m0) (memMate n m0) (memVisL n m0) (memVisR n m0)
            (memParR n m0) rankL rankR (memMatch n st) (memMate n st) (memDegR n st) curV) :
    ∃ st' t, Exec P rZ base augmentStepStmt st st' t ∧ t ≤ 14 ∧
      BaseInv n G st' ∧ st' rOuter = 1 ∧
      memVisL n st' = memVisL n m0 ∧ memVisR n st' = memVisR n m0 ∧ memParR n st' = memParR n m0 ∧
      ((st' rFound = 0 ∧ MatchingInv G (memMatch n st') (memMate n st') (memDegR n st') ∧
          matchCount (memMatch n st') = matchCount (memMatch n m0) + 1) ∨
       (st' rFound = 1 ∧ ∃ nextV : Fin n, st' rTarget = nextV.val ∧
          AugInv G (memMatch n m0) (memMate n m0) (memVisL n m0) (memVisR n m0)
            (memParR n m0) rankL rankR (memMatch n st') (memMate n st') (memDegR n st') nextV ∧
          rankR nextV < rankR curV)) := by
  have hcurU_lt : memParR n m0 curV < n := hr.parR_lt curV ha.curV_vis
  let curU : Fin n := ⟨memParR n m0 curV, hcurU_lt⟩
  have hnextV_lt : memMate n st curU < n := ha.mate_lt curU
  let nextV : Fin n := ⟨memMate n st curU, hnextV_lt⟩
  unfold augmentStepStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have r3 := hasCodeAt_seq_right r2
  have c4 := hasCodeAt_seq_left r3; have r4 := hasCodeAt_seq_right r3
  have c5 := hasCodeAt_seq_left r4; have r5 := hasCodeAt_seq_right r4
  have c6 := hasCodeAt_seq_left r5; have r6 := hasCodeAt_seq_right r5
  have c7 := hasCodeAt_seq_left r6; have r7 := hasCodeAt_seq_right r6
  have c8 := hasCodeAt_seq_left r7; have r8 := hasCodeAt_seq_right r7
  have c9 := hasCodeAt_seq_left r8; have r9 := hasCodeAt_seq_right r8
  have c10 := hasCodeAt_seq_left r9; have c11 := hasCodeAt_seq_right r9
  let a1 := Function.update st rPtr (baseWork n + 6 * n + curV.val)
  have e1 : Exec P rZ _ _ st a1 1 := exec_add_val c1 st (by rw [hinv.reg_BaseParR, hTarget])
  let a2 := Function.update a1 rCurU curU.val
  have e2 : Exec P rZ _ _ a1 a2 1 := exec_load_val c2 a1 (by
    simp only [a1, Function.update_self,
      Function.update_of_ne (by unfold baseWork; omega : baseWork n + 6 * n + curV.val ≠ rPtr)]
    exact congrFun hParR curV)
  let a3 := Function.update a2 rPtr (baseWork n + 4 * n + curU.val)
  have e3 : Exec P rZ _ _ a2 a3 1 := exec_add_val c3 a2 (by simp [a2, a1, hinv.reg_BaseMatch])
  let a4 := Function.update a3 rOldM (memMatch n st curU)
  have e4 : Exec P rZ _ _ a3 a4 1 := exec_load_val c4 a3 (by
    simp only [a3, Function.update_self,
      Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + curU.val ≠ rPtr),
      a2, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + curU.val ≠ rCurU),
      a1, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + curU.val ≠ rPtr)]; rfl)
  let a5 := Function.update a4 rPtr (baseWork n + 3 * n + curU.val)
  have e5 : Exec P rZ _ _ a4 a5 1 := exec_add_val c5 a4 (by simp [a4, a3, a2, a1, hinv.reg_BaseMate])
  let a6 := Function.update a5 rNextV nextV.val
  have e6 : Exec P rZ _ _ a5 a6 1 := exec_load_val c6 a5 (by
    simp only [a5, Function.update_self,
      Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + curU.val ≠ rPtr),
      a4, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + curU.val ≠ rOldM),
      a3, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + curU.val ≠ rPtr),
      a2, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + curU.val ≠ rCurU),
      a1, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + curU.val ≠ rPtr)]; rfl)
  let a7 := Function.update a6 rPtr (baseWork n + 4 * n + curU.val)
  have e7 : Exec P rZ _ _ a6 a7 1 := exec_add_val c7 a6 (by simp [a6, a5, a4, a3, a2, a1, hinv.reg_BaseMatch])
  let a8 := Function.update a7 (baseWork n + 4 * n + curU.val) 1
  have e8 : Exec P rZ _ _ a7 a8 1 := exec_store_val c8 a7 (by simp [a7])
    (by simp [a7, a6, a5, a4, a3, a2, a1, hinv.reg_One])
  let a9 := Function.update a8 rPtr (baseWork n + 3 * n + curU.val)
  have e9 : Exec P rZ _ _ a8 a9 1 := exec_add_val c9 a8 (by
    simp [a8, a7, a6, a5, a4, a3, a2, a1,
      Function.update_of_ne (by unfold baseWork; omega : rBaseMate ≠ baseWork n + 4 * n + curU.val),
      Function.update_of_ne (by unfold baseWork; omega : rCurU ≠ baseWork n + 4 * n + curU.val),
      hinv.reg_BaseMate])
  let a10 := Function.update a9 (baseWork n + 3 * n + curU.val) curV.val
  have e10 : Exec P rZ _ _ a9 a10 1 := exec_store_val c10 a9 (by simp [a9]) (by
    simp [a9, a8, a7, a6, a5, a4, a3, a2, a1,
      Function.update_of_ne (by unfold baseWork; omega : rTarget ≠ baseWork n + 4 * n + curU.val), hTarget])
  have ha10_inv : BaseInv n G a10 :=
    baseInv_update (baseInv_update_scratch (baseInv_update (baseInv_update_scratch
      (baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch
        (baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch hinv
          (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (Or.inr (by omega))) (by decide) (by decide)) (Or.inr (by omega))
  have ha10_arr_other : ∀ a, baseWork n ≤ a → a ≠ baseWork n + 4 * n + curU.val →
      a ≠ baseWork n + 3 * n + curU.val → a10 a = st a := fun a ha h1 h2 => by
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
      Function.update_of_ne h2, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr),
      Function.update_of_ne h1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rNextV),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rOldM),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rCurU)]
  have ha10_match : memMatch n a10 = Function.update (memMatch n st) curU 1 := by
    funext x; simp only [memMatch, a10, a9,
      Function.update_of_ne (by have := curU.isLt; omega : baseWork n + 4 * n + x.val ≠ baseWork n + 3 * n + curU.val),
      Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + x.val ≠ rPtr)]
    by_cases hxu : x = curU
    · subst hxu; simp [a8]
    · have hne : baseWork n + 4 * n + x.val ≠ baseWork n + 4 * n + curU.val := by have := Fin.val_ne_of_ne hxu; omega
      simp [memMatch, a8, a7, a6, a5, a4, a3, a2, a1, Function.update_of_ne hne, Function.update_of_ne hxu,
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + x.val ≠ rPtr),
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + x.val ≠ rNextV),
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + x.val ≠ rOldM),
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 4 * n + x.val ≠ rCurU)]
  have ha10_mate : memMate n a10 = Function.update (memMate n st) curU curV.val := by
    funext x; simp only [memMate, a10]
    by_cases hxu : x = curU
    · subst hxu; simp
    · have hne : baseWork n + 3 * n + x.val ≠ baseWork n + 3 * n + curU.val := by have := Fin.val_ne_of_ne hxu; omega
      rw [Function.update_of_ne hne, Function.update_of_ne hxu]
      simp [memMate, a9, a8, a7, a6, a5, a4, a3, a2, a1,
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + x.val ≠ rPtr),
        Function.update_of_ne (by have := x.isLt; omega : baseWork n + 3 * n + x.val ≠ baseWork n + 4 * n + curU.val),
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + x.val ≠ rNextV),
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + x.val ≠ rOldM),
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 3 * n + x.val ≠ rCurU)]
  have ha10_visL : memVisL n a10 = memVisL n m0 := by
    funext x; rw [memVisL, ha10_arr_other _ (by omega) (by have := x.isLt; omega) (by have := x.isLt; omega)]
    exact congrFun hVisL x
  have ha10_visR : memVisR n a10 = memVisR n m0 := by
    funext x; rw [memVisR, ha10_arr_other _ (by omega) (by have := x.isLt; omega) (by have := x.isLt; omega)]
    exact congrFun hVisR x
  have ha10_parR : memParR n a10 = memParR n m0 := by
    funext x; rw [memParR, ha10_arr_other _ (by omega) (by have := curU.isLt; omega) (by have := curU.isLt; omega)]
    exact congrFun hParR x
  have ha10_degR : memDegR n a10 = memDegR n st := by
    funext x; exact ha10_arr_other _ (by omega) (by have := curU.isLt; omega) (by have := curU.isLt; omega)
  have ha10_oldm : a10 rOldM = memMatch n st curU := by
    simp [a10, a9, a8, a7, a6, a5, a4,
      Function.update_of_ne (by unfold baseWork; omega : rOldM ≠ baseWork n + 3 * n + curU.val),
      Function.update_of_ne (by unfold baseWork; omega : rOldM ≠ baseWork n + 4 * n + curU.val)]
  have ha10_nextv : a10 rNextV = nextV.val := by
    simp [a10, a9, a8, a7, a6,
      Function.update_of_ne (by unfold baseWork; omega : rNextV ≠ baseWork n + 3 * n + curU.val),
      Function.update_of_ne (by unfold baseWork; omega : rNextV ≠ baseWork n + 4 * n + curU.val)]
  have ha10_out : a10 rOuter = 1 := by
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
      Function.update_of_ne (by unfold baseWork; omega : rOuter ≠ baseWork n + 3 * n + curU.val),
      Function.update_of_ne (by unfold baseWork; omega : rOuter ≠ baseWork n + 4 * n + curU.val), hOuter]
  have ha10_found : a10 rFound = 1 := by
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
      Function.update_of_ne (by unfold baseWork; omega : rFound ≠ baseWork n + 3 * n + curU.val),
      Function.update_of_ne (by unfold baseWork; omega : rFound ≠ baseWork n + 4 * n + curU.val), hFound]
  have epre := exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5
    (exec_seq e6 (exec_seq e7 (exec_seq e8 (exec_seq e9 e10))))))))
  by_cases h0 : memMatch n st curU = 0
  · let a11 := Function.update a10 rFound 0
    have e11 : Exec P rZ _ _ a10 a11 1 := exec_const (hasCodeAt_ifz_then c11) a10
    have e_if := exec_ifz_zero c11 (by rw [ha10_oldm, h0]) e11
    have ha11_inv : BaseInv n G a11 := baseInv_update_scratch ha10_inv (by decide) (by decide)
    have ha11_arr : ∀ a, baseWork n ≤ a → a11 a = a10 a := fun a ha => by
      simp [a11, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rFound)]
    have ⟨hm', hmc'⟩ := augInv_step_finish hr ha curU rfl h0
    refine ⟨a11, _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5
      (exec_seq e6 (exec_seq e7 (exec_seq e8 (exec_seq e9 (exec_seq e10 e_if))))))))),
      by omega, ha11_inv, by simp [a11, ha10_out],
      by funext x; rw [memVisL, ha11_arr _ (by omega)]; exact congrFun ha10_visL x,
      by funext x; rw [memVisR, ha11_arr _ (by omega)]; exact congrFun ha10_visR x,
      by funext x; rw [memParR, ha11_arr _ (by omega)]; exact congrFun ha10_parR x,
      Or.inl ⟨by simp [a11], ?_, ?_⟩⟩
    · have hM : memMatch n a11 = Function.update (memMatch n st) curU 1 := by
        funext x; rw [memMatch, ha11_arr _ (by omega)]; exact congrFun ha10_match x
      have hMt : memMate n a11 = Function.update (memMate n st) curU curV.val := by
        funext x; rw [memMate, ha11_arr _ (by omega)]; exact congrFun ha10_mate x
      have hD : memDegR n a11 = memDegR n st := by
        funext x; rw [memDegR, ha11_arr _ (by omega)]; exact congrFun ha10_degR x
      rw [hM, hMt, hD]; exact hm'
    · have hM : memMatch n a11 = Function.update (memMatch n st) curU 1 := by
        funext x; rw [memMatch, ha11_arr _ (by omega)]; exact congrFun ha10_match x
      rw [hM]; exact hmc'
  · have h1 : memMatch n st curU = 1 := by have := ha.matched_le curU; omega
    let a11 := Function.update a10 rTarget nextV.val
    have e11 : Exec P rZ _ _ a10 a11 1 := exec_add_val (hasCodeAt_ifz_else c11) a10
      (by rw [ha10_nextv, ha10_inv.reg_Z, Nat.add_zero])
    have ha11_inv : BaseInv n G a11 := baseInv_update_scratch ha10_inv (by decide) (by decide)
    have e_if := exec_ifz_nz c11 (by rw [ha10_oldm, h1]; omega) e11 ha11_inv.reg_Z
    have ha11_arr : ∀ a, baseWork n ≤ a → a11 a = a10 a := fun a ha => by
      simp [a11, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rTarget)]
    have ⟨ha', hrank_lt⟩ := augInv_step_continue hr ha curU rfl h1
    refine ⟨a11, _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5
      (exec_seq e6 (exec_seq e7 (exec_seq e8 (exec_seq e9 (exec_seq e10 e_if))))))))),
      by omega, ha11_inv, by simp [a11, ha10_out],
      by funext x; rw [memVisL, ha11_arr _ (by omega)]; exact congrFun ha10_visL x,
      by funext x; rw [memVisR, ha11_arr _ (by omega)]; exact congrFun ha10_visR x,
      by funext x; rw [memParR, ha11_arr _ (by omega)]; exact congrFun ha10_parR x,
      Or.inr ⟨by simp [a11, ha10_found], nextV, by simp [a11], ?_, hrank_lt⟩⟩
    · have hM : memMatch n a11 = Function.update (memMatch n st) curU 1 := by
        funext x; rw [memMatch, ha11_arr _ (by omega)]; exact congrFun ha10_match x
      have hMt : memMate n a11 = Function.update (memMate n st) curU curV.val := by
        funext x; rw [memMate, ha11_arr _ (by omega)]; exact congrFun ha10_mate x
      have hD : memDegR n a11 = memDegR n st := by
        funext x; rw [memDegR, ha11_arr _ (by omega)]; exact congrFun ha10_degR x
      rw [hM, hMt, hD]; exact ha'

private theorem exec_augment {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (augmentStmt.compile rZ base))
    {m : ℕ → ℕ} {rankL rankR : Fin n → ℕ} {vT : Fin n}
    (hinv : BaseInv n G m) (hOuter : m rOuter = 1) (hTarget : m rTarget = vT.val)
    (hm : MatchingInv G (memMatch n m) (memMate n m) (memDegR n m))
    (hr : ReachRanks G (memMatch n m) (memMate n m) (memVisL n m) (memVisR n m)
            (memParR n m) rankL rankR (n + 1) (n + 1))
    (hvis : memVisR n m vT = 1) (hdeg_lt : memDegR n m vT < 5) :
    ∃ m' t, Exec P rZ base augmentStmt m m' t ∧ t ≤ 18 * n + 50 ∧
      BaseInv n G m' ∧ m' rOuter = 1 ∧
      MatchingInv G (memMatch n m') (memMate n m') (memDegR n m') ∧
      matchCount (memMatch n m') = matchCount (memMatch n m) + 1 := by
  unfold augmentStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have r3 := hasCodeAt_seq_right r2
  have c4 := hasCodeAt_seq_left r3; have r4 := hasCodeAt_seq_right r3
  have c5 := hasCodeAt_seq_left r4; have c6 := hasCodeAt_seq_right r4
  let m1 := Function.update m rPtr (baseWork n + 5 * n + vT.val)
  have e1 : Exec P rZ _ _ m m1 1 := exec_add_val c1 m (by rw [hinv.reg_BaseDegR, hTarget])
  let m2 := Function.update m1 rVal (memDegR n m vT)
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_load_val c2 m1 (by
    simp only [m1, Function.update_self,
      Function.update_of_ne (by unfold baseWork; omega : baseWork n + 5 * n + vT.val ≠ rPtr)]; rfl)
  let m3 := Function.update m2 rVal (memDegR n m vT + 1)
  have e3 : Exec P rZ _ _ m2 m3 1 := exec_add_val c3 m2 (by simp [m2, m1, hinv.reg_One])
  let m4 := Function.update m3 (baseWork n + 5 * n + vT.val) (memDegR n m vT + 1)
  have e4 : Exec P rZ _ _ m3 m4 1 := exec_store_val c4 m3 (by simp [m3, m2, m1]) (by simp [m3])
  let m5 := Function.update m4 rFound 1
  have e5 : Exec P rZ _ _ m4 m5 1 := exec_const c5 m4
  have hm5_inv : BaseInv n G m5 :=
    baseInv_update_scratch (baseInv_update (baseInv_update_scratch (baseInv_update_scratch
      (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (Or.inr (by omega))) (by decide) (by decide)
  have hm5_other : ∀ a, baseWork n ≤ a → a ≠ baseWork n + 5 * n + vT.val → m5 a = m a := fun a ha hne => by
    simp [m5, m4, m3, m2, m1,
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rFound),
      Function.update_of_ne hne,
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr)]
  have hm5_degR : memDegR n m5 = Function.update (memDegR n m) vT (memDegR n m vT + 1) := by
    funext x; simp only [memDegR, m5, Function.update_of_ne (by unfold baseWork; omega : baseWork n + 5 * n + x.val ≠ rFound), m4]
    by_cases hxv : x = vT
    · subst hxv; simp
    · have hne : baseWork n + 5 * n + x.val ≠ baseWork n + 5 * n + vT.val := by have := Fin.val_ne_of_ne hxv; omega
      simp [memDegR, m3, m2, m1, Function.update_of_ne hne, Function.update_of_ne hxv,
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 5 * n + x.val ≠ rVal),
        Function.update_of_ne (by unfold baseWork; omega : baseWork n + 5 * n + x.val ≠ rPtr)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rOuter = 1 ∧
    memVisL n st = memVisL n m ∧ memVisR n st = memVisR n m ∧ memParR n st = memParR n m ∧
    ((st rFound = 0 ∧ MatchingInv G (memMatch n st) (memMate n st) (memDegR n st) ∧
        matchCount (memMatch n st) = matchCount (memMatch n m) + 1) ∨
     (st rFound = 1 ∧ ∃ curV : Fin n, st rTarget = curV.val ∧
        AugInv G (memMatch n m) (memMate n m) (memVisL n m) (memVisR n m)
          (memParR n m) rankL rankR (memMatch n st) (memMate n st) (memDegR n st) curV))
  let rankFn : (ℕ → ℕ) → ℕ := fun st =>
    if st rFound = 0 then 0
    else if h : st rTarget < n then rankR ⟨st rTarget, h⟩ + 1 else 0
  have hInv5 : Inv m5 := by
    have hL : memVisL n m5 = memVisL n m := by funext x; exact hm5_other _ (by omega) (by have := x.isLt; omega)
    have hR : memVisR n m5 = memVisR n m := by funext x; exact hm5_other _ (by omega) (by have := x.isLt; omega)
    have hP : memParR n m5 = memParR n m := by funext x; exact hm5_other _ (by omega) (by have := vT.isLt; omega)
    have hM : memMatch n m5 = memMatch n m := by funext x; exact hm5_other _ (by omega) (by have := x.isLt; omega)
    have hMt : memMate n m5 = memMate n m := by funext x; exact hm5_other _ (by omega) (by have := x.isLt; omega)
    refine ⟨hm5_inv, by simp [m5, m4, m3, m2, m1,
        Function.update_of_ne (by unfold baseWork; omega : rOuter ≠ baseWork n + 5 * n + vT.val), hOuter],
      hL, hR, hP, Or.inr ⟨by simp [m5], vT,
        by simp [m5, m4, m3, m2, m1,
          Function.update_of_ne (by unfold baseWork; omega : rTarget ≠ baseWork n + 5 * n + vT.val), hTarget],
        by rw [hM, hMt, hm5_degR]; exact augInv_init hm hvis hdeg_lt⟩⟩
  have hrank5 : rankFn m5 ≤ n + 2 := by
    have hm5_t : m5 rTarget = vT.val := by
      simp [m5, m4, m3, m2, m1,
        Function.update_of_ne (by unfold baseWork; omega : rTarget ≠ baseWork n + 5 * n + vT.val), hTarget]
    have hle := hr.rankR_le vT hvis
    have hlt : m5 rTarget < n := by rw [hm5_t]; exact vT.isLt
    have hfin : (⟨m5 rTarget, hlt⟩ : Fin n) = vT := Fin.ext hm5_t
    have hf1 : m5 rFound = 1 := by simp [m5]
    dsimp only [rankFn]
    rw [if_neg (by omega), dif_pos hlt, hfin]
    omega
  obtain ⟨m6, tw, ew, htw, ⟨h6_inv, h6_out, _, _, _, h6_res⟩, h6_f0⟩ :=
    exec_whileNZ c6 Inv rankFn 14 (by
      intro st ⟨sinv, sOut, sL, sR, sP, sRes⟩ hnz
      rcases sRes with ⟨hf0, _⟩ | ⟨hf1, curV, hcurV_eq, ha⟩
      · exact absurd hf0 hnz
      · obtain ⟨sm, ts, esm, hts, sm_inv, sm_out, sm_L, sm_R, sm_P, sm_res⟩ :=
          exec_augmentStep (hasCodeAt_while_body c6) sinv sOut hcurV_eq hf1 sL sR sP hr ha
        refine ⟨sm, ts, esm, hts, ⟨sm_inv, sm_out, sm_L, sm_R, sm_P,
          sm_res.imp id (fun ⟨hf1', v, hv, ha', _⟩ => ⟨hf1', v, hv, ha'⟩)⟩, sm_inv.reg_Z, ?_⟩
        dsimp only [rankFn]
        simp only [hf1, Nat.one_ne_zero, ↓reduceIte, hcurV_eq, curV.isLt, ↓reduceDIte, Fin.eta]
        rcases sm_res with ⟨smf0, _⟩ | ⟨smf1, nextV, hnextV_eq, _, hrank_lt⟩
        · simp [smf0]
        · simp only [smf1, Nat.one_ne_zero, ↓reduceIte, hnextV_eq, nextV.isLt, ↓reduceDIte, Fin.eta]
          omega) (n + 2) m5 hInv5 hrank5
  rcases h6_res with ⟨_, hm6, hmc6⟩ | ⟨hf1, _⟩
  · refine ⟨m6, _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5 ew)))),
      by omega, h6_inv, h6_out, hm6, hmc6⟩
  · omega

/-! #### 4. Main Loop, Filling `C`, and Copying `4n` Output (`mainLoopStmt`, `fillCStmt`, `copyOutput4nStmt`) -/

private theorem exec_mainLoop {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (mainLoopStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : BaseInv n G m)
    (hm : MatchingInv G (memMatch n m) (memMate n m) (memDegR n m)) :
    ∃ m' t, Exec P rZ base mainLoopStmt m m' t ∧
      t ≤ (n + 1) * ((n + 1) * (16 * n * n + 40 * n + 25) + 50 * n + 85) + 5 ∧
      BaseInv n G m' ∧
      let B : Finset (Fin n) := Finset.univ.filter (fun u => memVisL n m' u = 1)
      let R : Finset (Fin n) := Finset.univ.filter (fun v => memVisR n m' v = 1)
      let C : Finset (Fin n) := Finset.univ.filter (fun u => memVisL n m' u = 0 ∧ memVisR n m' u = 0)
      ∃ (hm' : MatchingInv G (memMatch n m') (memMate n m') (memDegR n m')),
        IsFlowDecomposition G B R C (fun u => ⟨memMate n m' u, hm'.mate_lt u⟩) ∧
        (∀ u : Fin n, memVisL n m' u + memVisR n m' u ≤ 1) := by
  unfold mainLoopStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have c2 := hasCodeAt_seq_right hc
  let m1 := Function.update m rOuter 1
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  have h1_inv : BaseInv n G m1 := baseInv_update_scratch hinv (by decide) (by decide)
  have hm1_arr : ∀ a, baseWork n ≤ a → m1 a = m a := fun a ha => by
    simp [m1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rOuter)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ (st rOuter = 0 ∨ st rOuter = 1) ∧
    MatchingInv G (memMatch n st) (memMate n st) (memDegR n st) ∧
    (st rOuter = 0 →
      ∃ rL rR, ReachRanks G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st)
                 (memParR n st) rL rR (n + 1) (n + 1) ∧
               ReachDone G (memMatch n st) (memMate n st) (memVisL n st) (memVisR n st) ∧
               ∀ v : Fin n, memVisR n st v = 1 → memDegR n st v = 5)
  let rankFn : (ℕ → ℕ) → ℕ := fun st =>
    if st rOuter = 0 then 0 else (n - matchCount (memMatch n st)) + 1
  have hInv1 : Inv m1 := by
    have hM : memMatch n m1 = memMatch n m := by funext x; exact hm1_arr _ (by omega)
    have hMt : memMate n m1 = memMate n m := by funext x; exact hm1_arr _ (by omega)
    have hD : memDegR n m1 = memDegR n m := by funext x; exact hm1_arr _ (by omega)
    exact ⟨h1_inv, Or.inr (by simp [m1]), by rw [hM, hMt, hD]; exact hm, fun h => by simp [m1] at h⟩
  let hstepBound := (n + 1) * (16 * n * n + 40 * n + 25) + 50 * n + 80
  obtain ⟨m2, tw, ew, htw, ⟨h2_inv, _, hm2, h2_done⟩, h2_out0⟩ :=
    exec_whileNZ c2 Inv rankFn hstepBound (by
      intro st ⟨sinv, sOut_or, smatch, _⟩ sOut_nz
      have sOut1 : st rOuter = 1 := by omega
      have hbc := hasCodeAt_while_body c2
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have b3 := hasCodeAt_seq_right br1
      obtain ⟨sm1, t1, rL, rR, e1', ht1, sm1_inv, sm1_out, sm1_M, sm1_Mt, sm1_D, sm1_rr, sm1_done⟩ :=
        exec_bfsWaves b1 sinv sOut1 smatch
      have sm1_match : MatchingInv G (memMatch n sm1) (memMate n sm1) (memDegR n sm1) := by
        rw [sm1_M, sm1_Mt, sm1_D]; exact smatch
      obtain ⟨sm2, t2, e2', ht2, sm2_inv, sm2_out, sm2_arr, sm2_res⟩ :=
        exec_findTarget b2 sm1_inv sm1_out sm1_rr.visR_le sm1_match.deg_le
      have h2L : memVisL n sm2 = memVisL n sm1 := by funext x; exact sm2_arr _ (by omega)
      have h2R : memVisR n sm2 = memVisR n sm1 := by funext x; exact sm2_arr _ (by omega)
      have h2P : memParR n sm2 = memParR n sm1 := by funext x; exact sm2_arr _ (by omega)
      have h2M : memMatch n sm2 = memMatch n sm1 := by funext x; exact sm2_arr _ (by omega)
      have h2Mt : memMate n sm2 = memMate n sm1 := by funext x; exact sm2_arr _ (by omega)
      have h2D : memDegR n sm2 = memDegR n sm1 := by funext x; exact sm2_arr _ (by omega)
      rcases sm2_res with ⟨hf0, hsat⟩ | ⟨hf1, vT, hvT_eq, hvT_vis, hvT_deg⟩
      · let sm3 := Function.update sm2 rOuter 0
        have e3' : Exec P rZ _ _ sm2 sm3 1 := exec_const (hasCodeAt_ifz_then b3) sm2
        have e_if := exec_ifz_zero b3 hf0 e3'
        have sm3_inv : BaseInv n G sm3 := baseInv_update_scratch sm2_inv (by decide) (by decide)
        have sm3_arr : ∀ a, baseWork n ≤ a → sm3 a = sm1 a := fun a ha => by
          simp [sm3, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rOuter), sm2_arr a ha]
        have h3L : memVisL n sm3 = memVisL n sm1 := by funext x; exact sm3_arr _ (by omega)
        have h3R : memVisR n sm3 = memVisR n sm1 := by funext x; exact sm3_arr _ (by omega)
        have h3P : memParR n sm3 = memParR n sm1 := by funext x; exact sm3_arr _ (by omega)
        have h3M : memMatch n sm3 = memMatch n sm1 := by funext x; exact sm3_arr _ (by omega)
        have h3Mt : memMate n sm3 = memMate n sm1 := by funext x; exact sm3_arr _ (by omega)
        have h3D : memDegR n sm3 = memDegR n sm1 := by funext x; exact sm3_arr _ (by omega)
        refine ⟨sm3, t1 + (t2 + (1 + 1)), exec_seq e1' (exec_seq e2' e_if), by omega,
          ⟨sm3_inv, Or.inl (by simp [sm3]), by rw [h3M, h3Mt, h3D]; exact sm1_match, fun _ =>
            ⟨rL, rR, by rw [h3M, h3Mt, h3L, h3R, h3P]; exact sm1_rr,
             by rw [h3M, h3Mt, h3L, h3R]; exact sm1_done,
             fun v hv => by rw [h3D]; exact hsat v (by rwa [h3R] at hv)⟩⟩,
          sm3_inv.reg_Z, ?_⟩
        simp only [rankFn, sOut1, sm3, Function.update_self, Nat.one_ne_zero, ↓reduceIte]
        omega
      · obtain ⟨sm3, t3, e3', ht3, sm3_inv, sm3_out, sm3_match, sm3_mc⟩ :=
          exec_augment (hasCodeAt_ifz_else b3) sm2_inv sm2_out hvT_eq
            (by rw [h2M, h2Mt, h2D]; exact sm1_match)
            (by rw [h2M, h2Mt, h2L, h2R, h2P]; exact sm1_rr)
            (by rw [h2R]; exact hvT_vis) (by rw [h2D]; exact hvT_deg)
        have e_if := exec_ifz_nz b3 (by omega) e3' sm3_inv.reg_Z
        refine ⟨sm3, t1 + (t2 + (1 + t3 + 1)), exec_seq e1' (exec_seq e2' e_if), by omega,
          ⟨sm3_inv, Or.inr sm3_out, sm3_match, fun h => by omega⟩, sm3_inv.reg_Z, ?_⟩
        simp only [rankFn, sOut1, sm3_out, Nat.one_ne_zero, ↓reduceIte]
        rw [h2M, sm1_M] at sm3_mc
        have hle1 := matchCount_le (memMatch n sm3)
        omega) (n + 1) m1 hInv1 (by dsimp only [rankFn]; simp only [m1, Function.update_self, Nat.one_ne_zero, ↓reduceIte]; omega)
  obtain ⟨rL, rR, h2_rr, h2_rd, h2_sat⟩ := h2_done h2_out0
  have ⟨hfd, hsum_le⟩ := flowDecomposition_of_no_augment hm2 h2_rr h2_rd h2_sat
  refine ⟨m2, 1 + tw, exec_seq e1 ew, ?_, h2_inv, hm2, hfd, hsum_le⟩
  have hmul : (n + 1) * (hstepBound + 2) ≤ (n + 1) * ((n + 1) * (16 * n * n + 40 * n + 25) + 50 * n + 85) :=
    Nat.mul_le_mul_left (n + 1) (by omega)
  omega

private theorem exec_fillC {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (fillCStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : BaseInv n G m) (hsum_le : ∀ u : Fin n, memVisL n m u + memVisR n m u ≤ 1) :
    ∃ m' t, Exec P rZ base fillCStmt m m' t ∧ t ≤ 14 * n + 6 ∧
      BaseInv n G m' ∧
      memVisL n m' = memVisL n m ∧ memVisR n m' = memVisR n m ∧ memMate n m' = memMate n m ∧
      (∀ u : Fin n, memArrC n m' u = if memVisL n m u = 0 ∧ memVisR n m u = 0 then 1 else 0) := by
  unfold fillCStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
  let m1 := Function.update m rU 0
  have e1 : Exec P rZ _ _ m m1 1 := exec_const c1 m
  let m2 := Function.update m1 rRemU n
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1, hinv.reg_N, hinv.reg_Z])
  have hinv2 : BaseInv n G m2 :=
    baseInv_update_scratch (baseInv_update_scratch hinv (by decide) (by decide)) (by decide) (by decide)
  have hm2_arr : ∀ a, baseWork n ≤ a → m2 a = m a := fun a ha => by
    simp [m2, m1, Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemU),
      Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rU)]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    BaseInv n G st ∧ st rU + st rRemU = n ∧
    memVisL n st = memVisL n m ∧ memVisR n st = memVisR n m ∧ memMate n st = memMate n m ∧
    (∀ u : Fin n, u.val < st rU →
      memArrC n st u = if memVisL n m u = 0 ∧ memVisR n m u = 0 then 1 else 0)
  have hInv2 : Inv m2 := ⟨hinv2, by simp [m2, m1],
    by funext x; exact hm2_arr _ (by omega), by funext x; exact hm2_arr _ (by omega),
    by funext x; exact hm2_arr _ (by omega), fun u hu => by simp [m2, m1] at hu⟩
  obtain ⟨m3, tw, ew, htw, ⟨h3_inv, h3_ur, h3_L, h3_R, h3_Mt, h3_C⟩, h3_rem⟩ :=
    exec_whileNZ c3 Inv (fun st => st rRemU) 10 (by
      intro st ⟨sinv, sUR, sL, sR, sMt, sC⟩ hnz
      have hu_lt : st rU < n := by omega
      let cur : Fin n := ⟨st rU, hu_lt⟩
      have hbc := hasCodeAt_while_body c3
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have br2 := hasCodeAt_seq_right br1
      have b3 := hasCodeAt_seq_left br2; have br3 := hasCodeAt_seq_right br2
      have b4 := hasCodeAt_seq_left br3; have br4 := hasCodeAt_seq_right br3
      have b5 := hasCodeAt_seq_left br4; have br5 := hasCodeAt_seq_right br4
      have b6 := hasCodeAt_seq_left br5; have br6 := hasCodeAt_seq_right br5
      have b7 := hasCodeAt_seq_left br6; have br7 := hasCodeAt_seq_right br6
      have b8 := hasCodeAt_seq_left br7; have br8 := hasCodeAt_seq_right br7
      have b9 := hasCodeAt_seq_left br8; have b10 := hasCodeAt_seq_right br8
      let a1 := Function.update st rPtr (baseWork n + cur.val)
      have ea1 : Exec P rZ _ _ st a1 1 := exec_add_val b1 st (by rw [sinv.reg_BaseVisL])
      let a2 := Function.update a1 rVal (memVisL n m cur)
      have ea2 : Exec P rZ _ _ a1 a2 1 := exec_load_val b2 a1 (by
        simp only [a1, Function.update_self,
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + cur.val ≠ rPtr)]
        exact congrFun sL cur)
      let a3 := Function.update a2 rTmp (1 - memVisL n m cur)
      have ea3 : Exec P rZ _ _ a2 a3 1 := exec_sub_val b3 a2 (by simp [a2, a1, sinv.reg_One])
      let a4 := Function.update a3 rPtr (baseWork n + n + cur.val)
      have ea4 : Exec P rZ _ _ a3 a4 1 := exec_add_val b4 a3 (by simp [a3, a2, a1, sinv.reg_BaseVisR, cur])
      let a5 := Function.update a4 rVal (memVisR n m cur)
      have ea5 : Exec P rZ _ _ a4 a5 1 := exec_load_val b5 a4 (by
        simp only [a4, Function.update_self,
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + cur.val ≠ rPtr),
          a3, Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + cur.val ≠ rTmp),
          a2, Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + cur.val ≠ rVal),
          a1, Function.update_of_ne (by unfold baseWork; omega : baseWork n + n + cur.val ≠ rPtr)]
        exact congrFun sR cur)
      let cval : ℕ := (1 - memVisL n m cur) - memVisR n m cur
      let a6 := Function.update a5 rTmp cval
      have ea6 : Exec P rZ _ _ a5 a6 1 := exec_sub_val b6 a5 (by simp [a5, a4, a3, cval])
      let a7 := Function.update a6 rPtr (baseWork n + 2 * n + cur.val)
      have ea7 : Exec P rZ _ _ a6 a7 1 := exec_add_val b7 a6 (by simp [a6, a5, a4, a3, a2, a1, sinv.reg_BaseC, cur])
      let a8 := Function.update a7 (baseWork n + 2 * n + cur.val) cval
      have ea8 : Exec P rZ _ _ a7 a8 1 := exec_store_val b8 a7 (by simp [a7]) (by simp [a7, a6])
      let a9 := Function.update a8 rU (st rU + 1)
      have ea9 : Exec P rZ _ _ a8 a9 1 := exec_add_val b9 a8 (by
        simp [a8, a7, a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rU ≠ baseWork n + 2 * n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rOne ≠ baseWork n + 2 * n + cur.val),
          sinv.reg_One])
      let a10 := Function.update a9 rRemU (st rRemU - 1)
      have ea10 : Exec P rZ _ _ a9 a10 1 := exec_sub_val b10 a9 (by
        simp [a9, a8, a7, a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork; omega : rRemU ≠ baseWork n + 2 * n + cur.val),
          Function.update_of_ne (by unfold baseWork; omega : rOne ≠ baseWork n + 2 * n + cur.val),
          sinv.reg_One])
      have ha10_inv : BaseInv n G a10 :=
        baseInv_update_scratch (baseInv_update_scratch (baseInv_update (baseInv_update_scratch
          (baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch
            (baseInv_update_scratch (baseInv_update_scratch (baseInv_update_scratch sinv
              (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (by decide) (by decide)) (Or.inr (by omega))) (by decide) (by decide)) (by decide) (by decide)
      have ha10_arr_other : ∀ a, baseWork n ≤ a → a ≠ baseWork n + 2 * n + cur.val → a10 a = st a := fun a ha hne => by
        simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rRemU),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rU),
          Function.update_of_ne hne,
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rPtr),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rTmp),
          Function.update_of_ne (by unfold baseWork at ha; omega : a ≠ rVal)]
      have hcval_eq : cval = if memVisL n m cur = 0 ∧ memVisR n m cur = 0 then 1 else 0 := by
        have := hsum_le cur; dsimp [cval]; split_ifs <;> omega
      refine ⟨a10, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))),
        exec_seq ea1 (exec_seq ea2 (exec_seq ea3 (exec_seq ea4 (exec_seq ea5
          (exec_seq ea6 (exec_seq ea7 (exec_seq ea8 (exec_seq ea9 ea10)))))))), le_rfl,
        ⟨ha10_inv, by simp [a10, a9]; omega,
         by funext x; rw [memVisL, ha10_arr_other _ (by omega) (by have := x.isLt; omega)]; exact congrFun sL x,
         by funext x; rw [memVisR, ha10_arr_other _ (by omega) (by have := x.isLt; omega)]; exact congrFun sR x,
         by funext x; rw [memMate, ha10_arr_other _ (by omega) (by have := cur.isLt; omega)]; exact congrFun sMt x,
         ?_⟩,
        ha10_inv.reg_Z, by simp [a10]; omega⟩
      intro u hu
      simp only [a10, a9, Function.update_of_ne (by decide : rU ≠ rRemU), Function.update_self] at hu
      by_cases huc : u = cur
      · subst huc
        simp only [memArrC, a10, a9, a8,
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + 2 * n + cur.val ≠ rRemU),
          Function.update_of_ne (by unfold baseWork; omega : baseWork n + 2 * n + cur.val ≠ rU),
          Function.update_self]
        exact hcval_eq
      · have hlt' : u.val < st rU := by have := Fin.val_ne_of_ne huc; dsimp [cur] at this; omega
        rw [memArrC, ha10_arr_other _ (by omega) (by have := Fin.val_ne_of_ne huc; omega)]
        exact sC u hlt') n m2 hInv2 (by simp [m2])
  refine ⟨m3, _, exec_seq e1 (exec_seq e2 ew), by omega, h3_inv, h3_L, h3_R, h3_Mt,
    fun u => h3_C u (by have := u.isLt; omega)⟩

private theorem exec_copyDown :
    ∀ (k : ℕ) {P : List Instr} {base baseSrc : ℕ},
      HasCodeAt P base ((copyDownStmt k).compile rZ base) →
      ∀ {m : ℕ → ℕ},
        k + 1 < baseSrc →
        (1 ≤ k → m 1 = baseSrc + k) →
        m 0 = 1 →
        ∃ m' t, Exec P rZ base (copyDownStmt k) m m' t ∧ t ≤ 2 * k ∧
          m' 0 = 1 ∧
          (1 ≤ k → m' 1 = baseSrc + 1) ∧
          (∀ j, 2 ≤ j → j ≤ k → m' j = m (baseSrc + j)) ∧
          (∀ j, k < j → m' j = m j) := by
  intro k
  induction k with
  | zero =>
    intro P base baseSrc _ m _ _ h0
    exact ⟨m, 0, exec_nop m, by omega, h0, fun h => by omega, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro P base baseSrc hc m hbase h1 h0
    cases k with
    | zero =>
      exact ⟨m, 0, exec_nop m, by omega, h0, fun _ => h1 (by omega),
        fun j h1' h2' => by omega, fun _ _ => rfl⟩
    | succ k' =>
      unfold copyDownStmt at hc ⊢
      have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
      have c2 := hasCodeAt_seq_left r1; have c3 := hasCodeAt_seq_right r1
      have hm1 : m 1 = baseSrc + (k' + 2) := h1 (by omega)
      let m1 := Function.update m (k' + 2) (m (baseSrc + (k' + 2)))
      have e1 : Exec P rZ _ _ m m1 1 := exec_load_val c1 m (by rw [hm1])
      let m2 := Function.update m1 1 (baseSrc + (k' + 1))
      have e2 : Exec P rZ _ _ m1 m2 1 := exec_sub_val c2 m1 (by
        simp [m1, Function.update_of_ne (by omega : (1 : ℕ) ≠ k' + 2),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ k' + 2), hm1, h0])
      obtain ⟨m3, t3, e3, ht3, hm3_0, hm3_1, hm3_lo, hm3_hi⟩ :=
        ih (baseSrc := baseSrc) (m := m2) c3 (by omega) (fun _ => by simp [m2])
          (by simp [m2, m1, Function.update_of_ne (by omega : (0 : ℕ) ≠ k' + 2), h0])
      refine ⟨m3, 1 + (1 + t3), exec_seq e1 (exec_seq e2 e3), by omega,
        hm3_0, fun _ => hm3_1 (by omega), ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = k' + 2
        · subst hjeq
          rw [hm3_hi (k' + 2) (by omega)]
          simp [m2, m1, Function.update_of_ne (by omega : k' + 2 ≠ 1)]
        · rw [hm3_lo j hj1 (by omega)]
          simp [m2, m1, Function.update_of_ne (by omega : baseSrc + j ≠ 1),
            Function.update_of_ne (by omega : baseSrc + j ≠ k' + 2)]
      · intro j hj
        rw [hm3_hi j (by omega)]
        simp [m2, m1, Function.update_of_ne (by omega : j ≠ 1),
          Function.update_of_ne (by omega : j ≠ k' + 2)]

private theorem exec_copyOutput4n {P : List Instr} {base n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : HasCodeAt P base (copyOutput4nStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : BaseInv n G m) :
    ∃ m' t, Exec P rZ base copyOutput4nStmt m m' t ∧ t ≤ 30 * n + 80 ∧
      ∀ i < 4 * n, m' i = m (baseWork n + i) := by
  have hn := hinv.hn
  have hbw_gt_4n : 4 * n < baseWork n := by
    unfold baseWork
    have : 2 * (n - 1) * (n - 1) ≥ 0 := Nat.zero_le _
    nlinarith
  have hbw_ge : 70 ≤ baseWork n := by unfold baseWork; omega
  unfold copyOutput4nStmt seqList at hc ⊢
  have c1 := hasCodeAt_seq_left hc; have r1 := hasCodeAt_seq_right hc
  have c2 := hasCodeAt_seq_left r1; have r2 := hasCodeAt_seq_right r1
  have c3 := hasCodeAt_seq_left r2; have r3 := hasCodeAt_seq_right r2
  have c4 := hasCodeAt_seq_left r3; have r4 := hasCodeAt_seq_right r3
  have c5 := hasCodeAt_seq_left r4; have r5 := hasCodeAt_seq_right r4
  have c6 := hasCodeAt_seq_left r5; have r6 := hasCodeAt_seq_right r5
  have c7 := hasCodeAt_seq_left r6; have r7 := hasCodeAt_seq_right r6
  have c8 := hasCodeAt_seq_left r7; have r8 := hasCodeAt_seq_right r7
  have c9 := hasCodeAt_seq_left r8; have r9 := hasCodeAt_seq_right r8
  have c10 := hasCodeAt_seq_left r9; have r10 := hasCodeAt_seq_right r9
  have c11 := hasCodeAt_seq_left r10; have c12 := hasCodeAt_seq_right r10
  let m1 := Function.update m rTmp (2 * n)
  have e1 : Exec P rZ _ _ m m1 1 := exec_add_val c1 m (by rw [hinv.reg_N]; omega)
  let m2 := Function.update m1 rTmp (4 * n)
  have e2 : Exec P rZ _ _ m1 m2 1 := exec_add_val c2 m1 (by simp [m1]; omega)
  let m3 := Function.update m2 rU 28
  have e3 : Exec P rZ _ _ m2 m3 1 := exec_const c3 m2
  let m4 := Function.update m3 rRemU (4 * n - 28)
  have e4 : Exec P rZ _ _ m3 m4 1 := exec_sub_val c4 m3 (by simp [m3, m2])
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    st rZ = 0 ∧ st rOne = 1 ∧ st rBaseVisL = baseWork n ∧
    28 ≤ st rU ∧ st rU + st rRemU = max (4 * n) 28 ∧
    (∀ k, 28 ≤ k → k < st rU → st k = m (baseWork n + k)) ∧
    (∀ a, baseWork n ≤ a → st a = m a)
  have hInv4 : Inv m4 := ⟨by simp [m4, m3, m2, m1, hinv.reg_Z],
    by simp [m4, m3, m2, m1, hinv.reg_One], by simp [m4, m3, m2, m1, hinv.reg_BaseVisL],
    by simp [m4, m3], by simp [m4, m3]; omega, fun k hk1 hk2 => by simp [m4, m3] at hk2; omega,
    fun a ha => by
      simp [m4, m3, m2, m1, Function.update_of_ne (by omega : a ≠ rRemU),
        Function.update_of_ne (by omega : a ≠ rU), Function.update_of_ne (by omega : a ≠ rTmp)]⟩
  obtain ⟨m5, tw, ew, htw, ⟨_, _, hm5_BV, _, hm5_ur, hm5_cop, hm5_hi⟩, hm5_rem⟩ :=
    exec_whileNZ c5 Inv (fun st => st rRemU) 5 (by
      intro st ⟨sZ, sOne, sBV, sU28, sUR, sCop, sHi⟩ hnz
      have hu_lt_4n : st rU < 4 * n := by omega
      have hu_lt_bw : st rU < baseWork n := by omega
      have hbc := hasCodeAt_while_body c5
      have b1 := hasCodeAt_seq_left hbc; have br1 := hasCodeAt_seq_right hbc
      have b2 := hasCodeAt_seq_left br1; have br2 := hasCodeAt_seq_right br1
      have b3 := hasCodeAt_seq_left br2; have br3 := hasCodeAt_seq_right br2
      have b4 := hasCodeAt_seq_left br3; have b5 := hasCodeAt_seq_right br3
      let a1 := Function.update st rPtr (baseWork n + st rU)
      have ea1 : Exec P rZ _ _ st a1 1 := exec_add_val b1 st (by rw [sBV])
      let a2 := Function.update a1 rVal (m (baseWork n + st rU))
      have ea2 : Exec P rZ _ _ a1 a2 1 := exec_load_val b2 a1 (by
        simp only [a1, Function.update_self,
          Function.update_of_ne (by omega : baseWork n + st rU ≠ rPtr)]
        exact sHi _ (by omega))
      let a3 := Function.update a2 (st rU) (m (baseWork n + st rU))
      have ea3 : Exec P rZ _ _ a2 a3 1 := exec_store_val b3 a2 (by simp [a2, a1]) (by simp [a2])
      let a4 := Function.update a3 rU (st rU + 1)
      have ea4 : Exec P rZ _ _ a3 a4 1 := exec_add_val b4 a3 (by
        simp [a3, a2, a1, Function.update_of_ne (by omega : rU ≠ st rU),
          Function.update_of_ne (by omega : rOne ≠ st rU), sOne])
      let a5 := Function.update a4 rRemU (st rRemU - 1)
      have ea5 : Exec P rZ _ _ a4 a5 1 := exec_sub_val b5 a4 (by
        simp [a4, a3, a2, a1, Function.update_of_ne (by omega : rRemU ≠ st rU),
          Function.update_of_ne (by omega : rOne ≠ st rU), sOne])
      refine ⟨a5, 1 + (1 + (1 + (1 + 1))),
        exec_seq ea1 (exec_seq ea2 (exec_seq ea3 (exec_seq ea4 ea5))), le_rfl,
        ⟨by simp [a5, a4, a3, a2, a1, Function.update_of_ne (by omega : rZ ≠ st rU), sZ],
         by simp [a5, a4, a3, a2, a1, Function.update_of_ne (by omega : rOne ≠ st rU), sOne],
         by simp [a5, a4, a3, a2, a1, Function.update_of_ne (by omega : rBaseVisL ≠ st rU), sBV],
         by simp [a5, a4]; omega,
         by simp [a5, a4]; omega,
         ?_,
         fun a ha => by
           simp [a5, a4, a3, a2, a1, Function.update_of_ne (by omega : a ≠ rRemU),
             Function.update_of_ne (by omega : a ≠ rU), Function.update_of_ne (by omega : a ≠ st rU),
             Function.update_of_ne (by omega : a ≠ rVal), Function.update_of_ne (by omega : a ≠ rPtr),
             sHi a ha]⟩,
        by simp [a5, a4, a3, a2, a1, Function.update_of_ne (by omega : rZ ≠ st rU), sZ],
        by simp [a5]; omega⟩
      intro k hk1 hk2
      simp only [a5, a4, Function.update_of_ne (by decide : rU ≠ rRemU), Function.update_self] at hk2
      by_cases hkeq : k = st rU
      · subst hkeq
        simp [a5, a4, a3, Function.update_of_ne (by omega : st rU ≠ rRemU),
          Function.update_of_ne (by omega : st rU ≠ rU)]
      · simp [a5, a4, a3, a2, a1, Function.update_of_ne (by omega : k ≠ rRemU),
          Function.update_of_ne (by omega : k ≠ rU), Function.update_of_ne hkeq,
          Function.update_of_ne (by omega : k ≠ rVal), Function.update_of_ne (by omega : k ≠ rPtr)]
        exact sCop k hk1 (by omega)) (4 * n) m4 hInv4 (by simp only [m4, Function.update_self]; omega)
  have hm5_U_ge : 4 * n ≤ m5 rU := by omega
  let m6 := Function.update m5 rTmp 27
  have e6 : Exec P rZ _ _ m5 m6 1 := exec_const c6 m5
  let m7 := Function.update m6 1 (baseWork n + 27)
  have e7 : Exec P rZ _ _ m6 m7 1 := exec_add_val c7 m6 (by simp [m6, hm5_BV])
  let m8 := Function.update m7 0 1
  have e8 : Exec P rZ _ _ m7 m8 1 := exec_const c8 m7
  have hm8_ge28 : ∀ a, 28 ≤ a → m8 a = m5 a := fun a ha => by
    simp [m8, m7, m6, Function.update_of_ne (by omega : a ≠ 0),
      Function.update_of_ne (by omega : a ≠ 1), Function.update_of_ne (by omega : a ≠ rTmp)]
  obtain ⟨m9, td, e9, htd, hm9_0, hm9_1, hm9_lo, hm9_hi⟩ :=
    exec_copyDown 27 (baseSrc := baseWork n) (m := m8) c9 (by omega) (fun _ => by simp [m8, m7]) (by simp [m8])
  let m10 := Function.update m9 0 (baseWork n)
  have e10 : Exec P rZ _ _ m9 m10 1 := exec_sub_val c10 m9 (by rw [hm9_1 (by omega), hm9_0]; omega)
  let m11 := Function.update m10 0 (m (baseWork n))
  have e11 : Exec P rZ _ _ m10 m11 1 := exec_load_val c11 m10 (by
    simp only [m10, Function.update_self, Function.update_of_ne (by omega : baseWork n ≠ 0)]
    rw [hm9_hi _ (by omega), hm8_ge28 _ (by omega), hm5_hi _ le_rfl])
  let m12 := Function.update m11 1 (m (baseWork n + 1))
  have e12 : Exec P rZ _ _ m11 m12 1 := exec_load_val c12 m11 (by
    have hm11_1 : m11 1 = baseWork n + 1 := by simp [m11, m10, hm9_1 (by omega)]
    rw [hm11_1]
    simp only [m11, m10, Function.update_of_ne (by omega : baseWork n + 1 ≠ 0)]
    rw [hm9_hi _ (by omega), hm8_ge28 _ (by omega), hm5_hi _ (by omega)])
  refine ⟨m12, _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq ew
    (exec_seq e6 (exec_seq e7 (exec_seq e8 (exec_seq e9 (exec_seq e10 (exec_seq e11 e12)))))))))),
    by omega, ?_⟩
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [m12, m11]
  · by_cases hi1 : i = 1
    · subst hi1; simp [m12]
    · by_cases hi28 : i < 28
      · simp only [m12, m11, m10, Function.update_of_ne hi1, Function.update_of_ne hi0]
        rw [hm9_lo i (by omega) (by omega), hm8_ge28 _ (by omega), hm5_hi _ (by omega)]
      · simp only [m12, m11, m10, Function.update_of_ne hi1, Function.update_of_ne hi0]
        rw [hm9_hi i (by omega), hm8_ge28 i (by omega), hm5_cop i (by omega) (by omega)]

/-! #### 5. Full Program Correctness & Final Theorem -/

private theorem lemma6Prog_exec {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ T, IsHalted lemma6Prog (run lemma6Prog ⟨0, inputMem (encodeGraph G)⟩ T) ∧
      T ≤ 100 * (n + 1) ^ 4 + 300 ∧
      ∃ (B R C : Finset (Fin n)) (f : Fin n → Fin n),
        IsFlowDecomposition G B R C f ∧
        OutputIs (run lemma6Prog ⟨0, inputMem (encodeGraph G)⟩ T).mem
          (indicator B ++ indicator R ++ indicator C ++ tabulate (fun v => (f v : ℕ))) := by
  set m0 := inputMem (encodeGraph G)
  set bc := bodyStmt.compile rZ 1
  have hdef : lemma6Prog = ([Instr.jz rN (1 + bc.length)] ++ bc) ++ [Instr.halt] := rfl
  have hm0_0 : m0 rN = n := encodeGraph_get0 G
  have h0 : lemma6Prog[0]? = some (Instr.jz rN (1 + bc.length)) := by rw [hdef]; rfl
  have hhalt : lemma6Prog[1 + bc.length]? = some Instr.halt := by
    rw [hdef]
    have hlen : ([Instr.jz rN (1 + bc.length)] ++ bc).length = 1 + bc.length := by simp; omega
    rw [List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
    rfl
  have hbody : HasCodeAt lemma6Prog 1 (bodyStmt.compile rZ 1) := by
    have h1 : HasCodeAt lemma6Prog 0 ([Instr.jz rN (1 + bc.length)] ++ bc) := by
      rw [hdef]; exact hasCodeAt_self_append _ [Instr.halt]
    simpa [bc] using hasCodeAt_append_right h1
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, ?_, by omega, ∅, ∅, ∅, Fin.elim0, ?_, ?_⟩
    · have hrun : run lemma6Prog ⟨0, m0⟩ 1 = ⟨1 + bc.length, m0⟩ := by simp [run, step, h0, hm0_0]
      rw [hrun]; exact Or.inl hhalt
    · refine ⟨by simp, by simp, by simp, Finset.eq_empty_of_isEmpty _, fun u hu => by simp at hu,
        by classical ext x; exact Fin.elim0 x, by simp, ⟨fun v hv => by simp at hv, fun u hu => by simp at hu⟩⟩
    · have hrun : run lemma6Prog ⟨0, m0⟩ 1 = ⟨1 + bc.length, m0⟩ := by simp [run, step, h0, hm0_0]
      rw [hrun]
      intro i hi; simp [indicator, tabulate] at hi
  · have hn1 : 1 ≤ n := by omega
    unfold bodyStmt seqList at hbody
    have hb1 := hasCodeAt_seq_left hbody; have hbr1 := hasCodeAt_seq_right hbody
    have hb2 := hasCodeAt_seq_left hbr1; have hbr2 := hasCodeAt_seq_right hbr1
    have hb3 := hasCodeAt_seq_left hbr2; have hb4 := hasCodeAt_seq_right hbr2
    obtain ⟨m1, t1, e1, ht1, h1_inv, h1_match, _⟩ := exec_relocate (G := G) hn1 hb1
    obtain ⟨m2, t2, e2, ht2, h2_inv, hm2, hfd, hsum_le⟩ := exec_mainLoop hb2 h1_inv h1_match
    obtain ⟨m3, t3, e3, ht3, h3_inv, h3_L, h3_R, h3_Mt, h3_C⟩ := exec_fillC hb3 h2_inv hsum_le
    obtain ⟨m4, t4, e4, ht4, h4_out⟩ := exec_copyOutput4n hb4 h3_inv
    have eall : Exec lemma6Prog rZ 1 bodyStmt m0 m4 (t1 + (t2 + (t3 + t4))) :=
      exec_seq e1 (exec_seq e2 (exec_seq e3 e4))
    have hstep0 : run lemma6Prog ⟨0, m0⟩ 1 = ⟨1, m0⟩ := by simp [run, step, h0, hm0_0, hn0]
    have hrun : run lemma6Prog ⟨0, m0⟩ (1 + (t1 + (t2 + (t3 + t4)))) = ⟨1 + bc.length, m4⟩ := by
      rw [run_add, hstep0, show bc.length = bodyStmt.len from Stmt.compile_length rZ bodyStmt 1]
      exact eall
    let B : Finset (Fin n) := Finset.univ.filter (fun u => memVisL n m2 u = 1)
    let R : Finset (Fin n) := Finset.univ.filter (fun v => memVisR n m2 v = 1)
    let C : Finset (Fin n) := Finset.univ.filter (fun u => memVisL n m2 u = 0 ∧ memVisR n m2 u = 0)
    let f : Fin n → Fin n := fun u => ⟨memMate n m2 u, hm2.mate_lt u⟩
    refine ⟨1 + (t1 + (t2 + (t3 + t4))), ?_, ?_, B, R, C, f, hfd, ?_⟩
    · rw [hrun]; exact Or.inl hhalt
    · have h1b : (n + 1) * (16 * n * n + 40 * n + 25) + 50 * n + 85 ≤ 85 * (n + 1) ^ 3 := by nlinarith
      have h2b : (n + 1) * ((n + 1) * (16 * n * n + 40 * n + 25) + 50 * n + 85) ≤ 85 * (n + 1) ^ 4 := by
        calc (n + 1) * ((n + 1) * (16 * n * n + 40 * n + 25) + 50 * n + 85)
            ≤ (n + 1) * (85 * (n + 1) ^ 3) := Nat.mul_le_mul_left (n + 1) h1b
          _ = 85 * (n + 1) ^ 4 := by ring
      have h3b : 8 * (n * n) + 48 * n ≤ 15 * (n + 1) ^ 4 := by nlinarith
      omega
    · rw [hrun]
      intro i hi
      let l1 := indicator B
      let l2 := indicator R
      let l3 := indicator C
      let l4 := tabulate (fun v => (f v : ℕ))
      have hl1 : l1.length = n := indicator_len B
      have hl2 : l2.length = n := indicator_len R
      have hl3 : l3.length = n := indicator_len C
      have hl4 : l4.length = n := tabulate_len _
      have hout_len : (l1 ++ l2 ++ l3 ++ l4).length = 4 * n := by
        simp [hl1, hl2, hl3, hl4]; omega
      have hi4 : i < 4 * n := by rw [← hout_len]; exact hi
      dsimp only
      rw [h4_out i hi4, List.getD_eq_getElem _ _ hi]
      change m3 (baseWork n + i) = (l1 ++ l2 ++ l3 ++ l4)[i]
      by_cases h1i : i < n
      · rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
            List.getElem_append_left (by simp [hl1, hl2]; omega),
            List.getElem_append_left (by omega)]
        simp only [l1, indicator, List.getElem_map, List.getElem_finRange]
        let u : Fin n := ⟨i, h1i⟩
        have hL : m3 (baseWork n + i) = memVisL n m2 u := congrFun h3_L u
        rw [hL]
        have hu_le : memVisL n m2 u ≤ 1 := by have := hsum_le u; omega
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        change memVisL n m2 u = if memVisL n m2 u = 1 then 1 else 0
        split_ifs with h <;> omega
      · by_cases h2i : i < 2 * n
        · rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
              List.getElem_append_left (by simp [hl1, hl2]; omega),
              List.getElem_append_right (by omega)]
          simp only [l2, indicator, List.getElem_map, List.getElem_finRange, hl1]
          let u : Fin n := ⟨i - n, by omega⟩
          have hR : m3 (baseWork n + i) = memVisR n m2 u := by
            have heq : baseWork n + i = baseWork n + n + u.val := by dsimp [u]; omega
            rw [heq]; exact congrFun h3_R u
          rw [hR]
          have hu_le : memVisR n m2 u ≤ 1 := by have := hsum_le u; omega
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          change memVisR n m2 u = if memVisR n m2 u = 1 then 1 else 0
          split_ifs with h <;> omega
        · by_cases h3i : i < 3 * n
          · rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
                List.getElem_append_right (by simp [hl1, hl2]; omega)]
            simp only [l3, indicator, List.getElem_map, List.getElem_finRange, List.length_append, hl1, hl2]
            let u : Fin n := ⟨i - 2 * n, by omega⟩
            have hC : m3 (baseWork n + i) = memArrC n m3 u := by
              have heq : baseWork n + i = baseWork n + 2 * n + u.val := by dsimp [u]; omega
              rw [heq]; rfl
            rw [hC, h3_C u]
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
            have hidx : (⟨i - (n + n), by omega⟩ : Fin n) = u := Fin.ext (by dsimp [u]; omega)
            exact congrArg (fun x => if memVisL n m2 x = 0 ∧ memVisR n m2 x = 0 then 1 else 0) hidx.symm
          · rw [List.getElem_append_right (by simp [hl1, hl2, hl3]; omega)]
            simp only [l4, tabulate, List.getElem_map, List.getElem_finRange, List.length_append, hl1, hl2, hl3]
            let u : Fin n := ⟨i - 3 * n, by omega⟩
            have hMt : m3 (baseWork n + i) = memMate n m2 u := by
              have heq : baseWork n + i = baseWork n + 3 * n + u.val := by dsimp [u]; omega
              rw [heq]; exact congrFun h3_Mt u
            rw [hMt]
            have hidx : (⟨i - (n + n + n), by omega⟩ : Fin n) = u := Fin.ext (by dsimp [u]; omega)
            exact congrArg (fun x => memMate n m2 x) hidx.symm

private theorem lemma6_verified :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        RunsWithin prog (encodeGraph G) (polyBound c d n)
          (fun mem => ∃ (B R C : Finset (Fin n)) (f : Fin n → Fin n),
            IsFlowDecomposition G B R C f ∧
            OutputIs mem (indicator B ++ indicator R ++ indicator C ++
              tabulate (fun v => (f v : ℕ)))) := by
  generalize hK : progConstBound lemma6Prog = K
  let C0 := 5000000 + 10000 * (K + 1)
  refine ⟨lemma6Prog, C0, 8, ?_⟩
  intro n G
  obtain ⟨T, hHalt, hT, hQ⟩ := lemma6Prog_exec G
  let L0 := (K + 1) + (2 + n * n + 1)
  have hpoly : polyBound C0 8 n = ((C0 * (n + 1) ^ 8 : ℕ) : ℝ) := by
    unfold polyBound; push_cast; rfl
  rw [hpoly]
  have hpow1 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 (n + 1) (by omega)
  have hsq_le : n * n ≤ (n + 1) ^ 4 := by nlinarith
  have hT_le : T ≤ 400 * (n + 1) ^ 4 := by omega
  have hL0_le : L0 ≤ (K + 5) * (n + 1) ^ 4 := by dsimp [L0]; nlinarith
  have hlen : (encodeGraph G).length = 2 + n * n := encodeGraph_len G
  have hlen_le : (encodeGraph G).length ≤ 3 * (n + 1) ^ 4 := by rw [hlen]; nlinarith
  have hL0T : L0 + T ≤ (K + 405) * (n + 1) ^ 4 := by nlinarith
  have hB_time : T * (1 + 7 * (L0 + T)) ≤ C0 * (n + 1) ^ 8 := by
    have h1 : 1 + 7 * (L0 + T) ≤ (7 * K + 2836) * (n + 1) ^ 4 := by nlinarith
    have h2 : T * (1 + 7 * (L0 + T)) ≤ (400 * (n + 1) ^ 4) * ((7 * K + 2836) * (n + 1) ^ 4) :=
      Nat.mul_le_mul hT_le h1
    have h3 : 400 * (7 * K + 2836) ≤ C0 := by dsimp [C0]; omega
    calc T * (1 + 7 * (L0 + T))
        ≤ (400 * (n + 1) ^ 4) * ((7 * K + 2836) * (n + 1) ^ 4) := h2
      _ = (400 * (7 * K + 2836)) * (n + 1) ^ 8 := by ring
      _ ≤ C0 * (n + 1) ^ 8 := Nat.mul_le_mul_right _ h3
  have hB_space : ((encodeGraph G).length + T) * (2 * (L0 + T)) ≤ C0 * (n + 1) ^ 8 := by
    have h1 : (encodeGraph G).length + T ≤ 403 * (n + 1) ^ 4 := by omega
    have h2 : 2 * (L0 + T) ≤ (2 * K + 810) * (n + 1) ^ 4 := by nlinarith
    have h3 : ((encodeGraph G).length + T) * (2 * (L0 + T)) ≤
        (403 * (n + 1) ^ 4) * ((2 * K + 810) * (n + 1) ^ 4) := Nat.mul_le_mul h1 h2
    have h4 : 403 * (2 * K + 810) ≤ C0 := by dsimp [C0]; omega
    calc ((encodeGraph G).length + T) * (2 * (L0 + T))
        ≤ (403 * (n + 1) ^ 4) * ((2 * K + 810) * (n + 1) ^ 4) := h3
      _ = (403 * (2 * K + 810)) * (n + 1) ^ 8 := by ring
      _ ≤ C0 * (n + 1) ^ 8 := Nat.mul_le_mul_right _ h4
  exact runsWithin_of_steps lemma6Prog (encodeGraph G) n T L0 _
    (encodeGraph_le_n G)
    (by rw [hK]; exact le_trans (logLen_le_succ K) (by dsimp [L0]; omega))
    (le_trans (logLen_le_succ _) (by rw [hlen]; dsimp [L0]; omega))
    (le_trans (logLen_le_succ n) (by have : n ≤ n * n := Nat.le_mul_self n; dsimp [L0]; omega))
    (by dsimp [L0]; omega)
    hHalt hQ (C0 * (n + 1) ^ 8) hB_time hB_space

end CountingLinExt33.Lemma6Proof

open CountingLinExt33 CountingLinExt33.Main MinrankTW

theorem solution :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        RunsWithin prog (encodeGraph G) (polyBound c d n)
          (fun mem => ∃ (B R C : Finset (Fin n)) (f : Fin n → Fin n),
            IsFlowDecomposition G B R C f ∧
            OutputIs mem (indicator B ++ indicator R ++ indicator C ++
              tabulate (fun v => (f v : ℕ)))) :=
  CountingLinExt33.Lemma6Proof.lemma6_verified
