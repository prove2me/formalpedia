-- Prove2me | solution 1 for MinSumFPT.theorem_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:29:07.7217+00:00
-- url     : https://prove2.me/submissions/1d170560-78a0-4765-8027-d01219b8b1f7

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_f5.hex_10.Def_MinSumFPT_Machine
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost


namespace MinSumFPT.Disp

open MinSumFPT

variable (P : Program) {n : ℕ} (d : Fin n → Fin n → ℝ) (ω : ℕ → ℝ)

lemma step_halted_self (s : State) (h : s.halted = true) : step P d ω s = s := by
  simp [step, h]

lemma step_work (s : State) (h : s.halted = false) : (step P d ω s).work = s.work + 1 := by
  unfold step
  simp only [h, Bool.false_eq_true, if_false]
  split
  · rfl
  · rfl
  all_goals (first | rfl | simp [State.next])

lemma step_halted_mono (s : State) (h : s.halted = true) : (step P d ω s).halted = true := by
  rw [step_halted_self P d ω s h]; exact h

lemma step_halted_iff (s : State) (h : s.halted = false) :
    (step P d ω s).halted = true ↔ ∃ src, P[s.cfg.pc]? = some (.halt src) := by
  unfold step
  simp only [h, Bool.false_eq_true, if_false]
  split
  · rename_i hp; simp [h, hp]
  · rename_i hp; simp [h, hp]
  all_goals (rename_i hp; simp [State.next, h, hp])

lemma step_imem_neg (s : State) (hs : ∀ q, 0 ≤ s.cfg.ptrs q) (z : ℤ) (hz : z < 0) :
    (step P d ω s).imem z = s.imem z := by
  unfold step
  split
  · rfl
  · split
    all_goals (try rfl)
    all_goals (try simp [State.next])
    rename_i a b _
    rw [Function.update_of_ne]
    have := hs a; omega

lemma step_imem_halt (s : State) (h : s.halted = false) (src : ℕ)
    (hp : P[s.cfg.pc]? = some (.halt src)) : (step P d ω s).imem = s.imem := by
  simp [step, h, hp]

/-- The program counter and the halted flag after the first step do not depend on the inputs. -/
lemma step_init_indep {n' : ℕ} (k k' : ℕ) (ε ε' δ δ' : ℝ) (d' : Fin n' → Fin n' → ℝ) (ω' : ℕ → ℝ) :
    (step P d ω (initState n k ε δ)).cfg.pc = (step P d' ω' (initState n' k' ε' δ')).cfg.pc ∧
    (step P d ω (initState n k ε δ)).halted = (step P d' ω' (initState n' k' ε' δ')).halted := by
  unfold step initState
  simp only [Bool.false_eq_true, if_false]
  rcases h0 : P[0]? with _ | i
  · simp
  · cases i with
    | core c =>
      have hm : (P.map Instr.coreOf)[0]? = some c := by simp [h0, Instr.coreOf]
      cases c <;> simp [SmaleNinth.RAMStep, hm]
    | _ => simp [State.next]

end MinSumFPT.Disp


namespace MinSumFPT.Disp

open MinSumFPT Filter Topology

variable (P : Program)

lemma run_succ {n k : ℕ} (ε δ : ℝ) (d : Fin n → Fin n → ℝ) (ω : ℕ → ℝ) (t : ℕ) :
    run P n k ε δ d ω (t+1) = step P d ω (run P n k ε δ d ω t) := by
  unfold run; rw [Function.iterate_succ_apply']

lemma frozen {n k : ℕ} (ε δ : ℝ) (d : Fin n → Fin n → ℝ) (ω : ℕ → ℝ) (a : ℕ)
    (h : (run P n k ε δ d ω a).halted = true) : ∀ b, a ≤ b → run P n k ε δ d ω b = run P n k ε δ d ω a := by
  intro b hb
  induction b with
  | zero => have : a = 0 := by omega
            subst this; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hb with h' | h'
    · rw [h']
    · rw [run_succ, ih (by omega), step_halted_self P d ω _ h]

lemma halted_or_work {n k : ℕ} (ε δ : ℝ) (d : Fin n → Fin n → ℝ) (ω : ℕ → ℝ) :
    ∀ t, (run P n k ε δ d ω t).halted = true ∨ (run P n k ε δ d ω t).work = t := by
  intro t
  induction t with
  | zero => right; rfl
  | succ t ih =>
    rw [run_succ]
    cases hh : (run P n k ε δ d ω t).halted
    · rcases ih with ih | ih
      · rw [hh] at ih; exact absurd ih (by simp)
      · right; rw [step_work P d ω _ hh, ih]
    · left; exact step_halted_mono P d ω _ hh

lemma work_mono {n k : ℕ} (ε δ : ℝ) (d : Fin n → Fin n → ℝ) (ω : ℕ → ℝ) (a : ℕ) :
    ∀ b, a ≤ b → (run P n k ε δ d ω a).work ≤ (run P n k ε δ d ω b).work := by
  intro b hb
  induction b with
  | zero => have : a = 0 := by omega
            subst this; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hb with h' | h'
    · rw [h']
    · rw [run_succ]
      have := ih (by omega)
      cases hh : (run P n k ε δ d ω b).halted
      · rw [step_work P d ω _ hh]; omega
      · rw [step_halted_self P d ω _ hh]; exact this

lemma halted_two {n k : ℕ} (ε δ : ℝ) (d : Fin n → Fin n → ℝ) (ω : ℕ → ℝ) (t : ℕ)
    (h : (run P n k ε δ d ω t).halted = true) (hw : (run P n k ε δ d ω t).work ≤ 2) :
    (run P n k ε δ d ω 2).halted = true := by
  by_contra h2
  simp only [Bool.not_eq_true] at h2
  have ht : 3 ≤ t := by
    by_contra ht
    rw [frozen P ε δ d ω t h 2 (by omega)] at h2
    rw [h] at h2; exact absurd h2 (by simp)
  have hw2 : (run P n k ε δ d ω 2).work = 2 := by
    rcases halted_or_work P ε δ d ω 2 with h' | h'
    · rw [h'] at h2; exact absurd h2 (by simp)
    · exact h'
  have hw3 : (run P n k ε δ d ω 3).work = 3 := by
    rw [run_succ, step_work P d ω _ h2, hw2]
  have := work_mono P (k := k) ε δ d ω 3 t ht
  omega

lemma init_ptrs (n k : ℕ) (ε δ : ℝ) : ∀ q, 0 ≤ (initState n k ε δ).cfg.ptrs q := by
  intro q; simp [initState]

/-- Halting within two steps does not depend on the inputs. -/
lemma halted_two_transfer {n n' k k' : ℕ} (ε ε' δ δ' : ℝ) (d : Fin n → Fin n → ℝ)
    (d' : Fin n' → Fin n' → ℝ) (ω ω' : ℕ → ℝ) (h : (run P n k ε δ d ω 2).halted = true) :
    (run P n' k' ε' δ' d' ω' 2).halted = true := by
  have e2 : ∀ {m j : ℕ} (e r : ℝ) (D : Fin m → Fin m → ℝ) (w : ℕ → ℝ),
      run P m j e r D w 2 = step P D w (step P D w (initState m j e r)) := by
    intro m j e r D w; rfl
  rw [e2] at h ⊢
  obtain ⟨hpc, hh⟩ := step_init_indep P d ω k k' ε ε' δ δ' d' ω'
  cases h1 : (step P d ω (initState n k ε δ)).halted
  · rw [h1] at hh
    rw [step_halted_iff P d ω _ h1] at h
    rw [step_halted_iff P d' ω' _ hh.symm, ← hpc]; exact h
  · rw [h1] at hh
    exact step_halted_mono P d' ω' _ hh.symm

/-- After halting within two steps, the negative integer memory is untouched. -/
lemma imem_two {n k : ℕ} (ε δ : ℝ) (d : Fin n → Fin n → ℝ) (ω : ℕ → ℝ)
    (h : (run P n k ε δ d ω 2).halted = true) (z : ℤ) (hz : z < 0) :
    (run P n k ε δ d ω 2).imem z = 0 := by
  have e2 : run P n k ε δ d ω 2 = step P d ω (step P d ω (initState n k ε δ)) := rfl
  have h0 : (step P d ω (initState n k ε δ)).imem z = 0 := by
    rw [step_imem_neg P d ω _ (init_ptrs n k ε δ) z hz]
    simp [initState]; omega
  rw [e2] at h ⊢
  cases h1 : (step P d ω (initState n k ε δ)).halted
  · obtain ⟨src, hsrc⟩ := (step_halted_iff P d ω _ h1).1 h
    rw [step_imem_halt P d ω _ h1 src hsrc]; exact h0
  · rw [step_halted_self P d ω _ h1]; exact h0

lemma pseudo_zero (m : ℕ) : MinSumClust.IsPseudometric (fun _ _ : Fin m => (0 : ℝ)) := by
  refine ⟨fun _ => rfl, fun _ _ => le_refl _, fun _ _ => rfl, fun _ _ _ => by norm_num⟩

lemma budget_lt (C : ℝ) (g : ℕ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ((1 : ℕ) : ℝ) ^ (1 + g 1) * (2 : ℝ) ^ ((2 : ℝ) ^ (C * ((1 : ℕ) : ℝ) * Real.logb 2 (((1 : ℕ) : ℝ) / ε))) < 3 := by
  set a : ℝ := 1 / (2 * (|C| + 1)) with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  refine ⟨(2 : ℝ) ^ (-a), by positivity, ?_, ?_⟩
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  · have hlog : Real.logb 2 (((1 : ℕ) : ℝ) / (2 : ℝ) ^ (-a)) = a := by
      rw [Nat.cast_one, one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlog, Nat.cast_one, Real.one_rpow, one_mul, mul_one]
    have hu : C * a ≤ 1 / 2 := by
      have h1 : C * a ≤ |C| * a := by
        exact mul_le_mul_of_nonneg_right (le_abs_self C) ha0.le
      have h2 : |C| * a ≤ 1 / 2 := by
        rw [ha]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [abs_nonneg C]
      linarith
    have hs : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hv : (2 : ℝ) ^ (C * a) ≤ 3 / 2 := by
      calc (2 : ℝ) ^ (C * a) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
        _ = Real.sqrt 2 := by rw [Real.sqrt_eq_rpow]
        _ ≤ 3 / 2 := hs.le
    calc (2 : ℝ) ^ ((2 : ℝ) ^ (C * a)) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hv
      _ = 2 * Real.sqrt 2 := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
            Real.sqrt_eq_rpow]
      _ < 3 := by linarith

end MinSumFPT.Disp

open MinSumFPT MinSumFPT.Disp Filter Topology in
theorem solution : ¬ (∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1),
    ∃ P : Program, Admissible P ∧ ∃ (C : ℝ) (g : ℕ → ℝ), Tendsto g atTop (𝓝 0) ∧
      ∀ (n k : ℕ) (ε : ℝ) (d : Fin n → Fin n → ℝ), 1 ≤ n → 1 ≤ k → 0 < ε → ε < 1 →
        MinSumClust.IsPseudometric d →
        (∀ ω : ℕ → ℝ, ∃ (t : ℕ) (σ : Fin n → Fin k), OutputsLabelling (run P n k ε 0 d ω t) σ ∧
          ((run P n k ε 0 d ω t).work : ℝ) ≤
            (n : ℝ) ^ (1 + g n) * (2 : ℝ) ^ ((2 : ℝ) ^ (C * k * Real.logb 2 (k / ε))) ∧
          (k ≤ n → Function.Surjective σ)) ∧
        tapeLaw {ω | ∃ (t : ℕ) (σ : Fin n → Fin k), OutputsLabelling (run P n k ε 0 d ω t) σ ∧
            (1 + ε) * optCost d k < labCost d σ} ≤ ENNReal.ofReal δ) := by
  intro H
  obtain ⟨P, -, C, g, -, hP⟩ := H (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ε₁, hε0, hε1, hB⟩ := budget_lt C g
  -- the instance n = k = 1, ε = ε₁: the run must halt within two steps
  obtain ⟨t, σ, hO, hw, -⟩ := (hP 1 1 ε₁ (fun _ _ => 0) le_rfl le_rfl hε0 hε1 (pseudo_zero 1)).1 (fun _ => 0)
  have hw2 : (run P 1 1 ε₁ 0 (fun _ _ => 0) (fun _ => 0) t).work ≤ 2 := by
    have h3 : ((run P 1 1 ε₁ 0 (fun _ _ => 0) (fun _ => 0) t).work : ℝ) < 3 := lt_of_le_of_lt hw hB
    have h3' : (run P 1 1 ε₁ 0 (fun _ _ => 0) (fun _ => 0) t).work < 3 := by exact_mod_cast h3
    omega
  have h2 := halted_two P ε₁ 0 _ _ t hO.1 hw2
  -- hence the instance n = k = 2 also halts within two steps, with the all-zero labelling
  have h2' := halted_two_transfer P (n' := 2) (k' := 2) ε₁ (1 / 2) 0 0 (fun _ _ => 0)
    (fun _ _ => (0 : ℝ)) (fun _ => 0) (fun _ => 0) h2
  obtain ⟨t₂, σ₂, hO₂, -, hsurj⟩ :=
    (hP 2 2 (1 / 2) (fun _ _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (pseudo_zero 2)).1 (fun _ => 0)
  have heq : run P 2 2 (1 / 2) 0 (fun _ _ => 0) (fun _ => 0) t₂ =
      run P 2 2 (1 / 2) 0 (fun _ _ => 0) (fun _ => 0) 2 := by
    rcases le_total 2 t₂ with h | h
    · exact frozen P _ _ _ _ 2 h2' t₂ h
    · exact (frozen P _ _ _ _ t₂ hO₂.1 2 h).symm
  have hzero : ∀ v : Fin 2, ((σ₂ v : ℕ) : ℤ) = 0 := by
    intro v
    rw [← hO₂.2 v, heq]
    exact imem_two P _ _ _ _ h2' _ (by omega)
  obtain ⟨v, hv⟩ := hsurj le_rfl (1 : Fin 2)
  have := hzero v
  rw [hv] at this
  simp at this

