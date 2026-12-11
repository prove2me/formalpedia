-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.realToNat_outer_loop
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:24:32.713304+00:00
-- url     : https://prove2.me/submissions/e29fb153-270a-4115-bba2-0e25be834734

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem realToNat_iter_head (i acc : ℕ) (rem : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 3) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1) (h17 : s.nr 17 = i)
    (h40 : s.nr 40 = acc) (h60 : s.rr 60 = rem) :
    let a := (arithmeticStep realToNatKernel)^[3] s
    a.pc = 6 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = i ∧ a.nr 40 = acc ∧ a.nr 18 = 1 ∧ a.nr 19 = i ∧
    a.rr 60 = rem ∧ a.rr 64 = 1 ∧
    (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, realToNatKernel, hpc, hh, h0, h16, h17,
      h40, h60, Function.update_apply] <;>
    (try (intro r hr; split_ifs <;> omega)) <;>
    (try (intro r _ hr64; simp [hr64]))

private theorem realToNat_inner_step (j p : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 6) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1)
    (h18 : s.nr 18 = p) (h19 : s.nr 19 = j + 1)
    (h64 : s.rr 64 = (p : ℝ)) :
    let a := (arithmeticStep realToNatKernel)^[5] s
    a.pc = 6 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 18 = p + p ∧ a.nr 19 = j ∧ a.rr 64 = ((p + p : ℕ) : ℝ) ∧
    (∀ r, r ≠ 18 → r ≠ 19 → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hgt : ¬ s.nr 19 ≤ s.nr 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, realToNatKernel, hpc, hh, hgt,
      h0, h16, h18, h19, h64, Function.update_apply] <;>
    (try (push_cast; ring)) <;>
    (try (intro r hr18 hr19; split_ifs <;> omega)) <;>
    (try (intro r hr64; simp [hr64]))

private theorem realToNat_inner_loop (j p : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 6) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1)
    (h18 : s.nr 18 = p) (h19 : s.nr 19 = j)
    (h64 : s.rr 64 = (p : ℝ)) :
    let a := (arithmeticStep realToNatKernel)^[5 * j + 1] s
    a.pc = 11 ∧ a.halted = false ∧
      a.nr 18 = p * 2 ^ j ∧ a.rr 64 = ((p * 2 ^ j : ℕ) : ℝ) ∧
      (∀ r, r ≠ 18 → r ≠ 19 → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  induction j generalizing p s with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one, pow_zero, Nat.mul_one]
    have hle : s.nr 19 ≤ s.nr 0 := by omega
    simp [arithmeticStep, realToNatKernel, hpc, hh, hle, h18, h64]
  | succ j ih =>
    have hstep := realToNat_inner_step j p s hpc hh h0 h16 h18 h19 h64
    set s1 := (arithmeticStep realToNatKernel)^[5] s
    have hrec := ih (p + p) s1 hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
      hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2.1
    rw [show 5 * (j + 1) + 1 = (5 * j + 1) + 5 by omega, Function.iterate_add_apply]
    refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_, ?_,
      hrec.2.2.2.2.2.2.1.trans hstep.2.2.2.2.2.2.2.2.2.1,
      hrec.2.2.2.2.2.2.2.trans hstep.2.2.2.2.2.2.2.2.2.2⟩
    · rw [hrec.2.2.1]; ring
    · rw [hrec.2.2.2.1]; push_cast; ring
    · intro r hr18 hr19
      exact (hrec.2.2.2.2.1 r hr18 hr19).trans (hstep.2.2.2.2.2.2.2.1 r hr18 hr19)
    · intro r hr64
      exact (hrec.2.2.2.2.2.1 r hr64).trans (hstep.2.2.2.2.2.2.2.2.1 r hr64)

private theorem realToNat_branch_zero_take (s : ArithmeticState) (acc : ℕ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h18 : s.nr 18 = 1) (h40 : s.nr 40 = acc) (h17 : s.nr 17 = 0)
    (h0 : s.nr 0 = 0) (h60 : s.rr 60 = 1) (h64 : s.rr 64 = 1) :
    let a := (arithmeticStep realToNatKernel)^[4] s
    a.pc = 17 ∧ a.halted = false ∧ a.nr 40 = acc + 1 ∧
    (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hle1 : s.rr 64 ≤ s.rr 60 := by rw [h64, h60]
  have hle2 : s.nr 17 ≤ s.nr 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, realToNatKernel, hpc, hh,
      hle1, hle2, h18, h40, h17, h0, h60, h64, Function.update_apply] <;>
    (try (intro r hr; (try intro heq); omega)) <;>
    (try (intro r hr60 _; simp [hr60]))

private theorem realToNat_branch_zero_skip (s : ArithmeticState) (acc : ℕ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h40 : s.nr 40 = acc) (h17 : s.nr 17 = 0)
    (h0 : s.nr 0 = 0) (h60 : s.rr 60 = 0) (h64 : s.rr 64 = 1) :
    let a := (arithmeticStep realToNatKernel)^[2] s
    a.pc = 17 ∧ a.halted = false ∧ a.nr 40 = acc ∧
    (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hgt : ¬ s.rr 64 ≤ s.rr 60 := by rw [h64, h60]; norm_num
  have hle : s.nr 17 ≤ s.nr 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, realToNatKernel, hpc, hh,
      hgt, hle, h40, h17, h0]

private theorem realToNat_branch_succ_take (s : ArithmeticState)
    (i rem pow2 acc : ℕ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h18 : s.nr 18 = pow2) (h40 : s.nr 40 = acc) (h17 : s.nr 17 = i + 1)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1)
    (h60 : s.rr 60 = (rem : ℝ)) (h64 : s.rr 64 = (pow2 : ℝ))
    (hle : pow2 ≤ rem) :
    let a := (arithmeticStep realToNatKernel)^[6] s
    a.pc = 3 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = i ∧ a.nr 40 = acc + pow2 ∧ a.rr 60 = ((rem - pow2 : ℕ) : ℝ) ∧
    (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hleR : s.rr 64 ≤ s.rr 60 := by rw [h64, h60]; exact Nat.cast_le.mpr hle
  let rr1 := Function.update s.rr 60 ((rem : ℝ) - (pow2 : ℝ))
  let nr1 := Function.update s.nr 40 (acc + pow2)
  let nr2 := Function.update nr1 17 i
  have h17_1 : nr1 17 = i + 1 := by simp [nr1, h17]
  have h0_1 : nr1 0 = 0 := by simp [nr1, h0]
  have h16_1 : nr1 16 = 1 := by simp [nr1, h16]
  have hrun : (arithmeticStep realToNatKernel)^[6] s =
      {s with pc := 3, nr := nr2, rr := rr1} := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [show arithmeticStep realToNatKernel s = {s with pc := 12} from by
      simp [arithmeticStep, realToNatKernel, hpc, hh, hleR]]
    rw [show arithmeticStep realToNatKernel {s with pc := 12} =
      {s with pc := 13, rr := rr1} from by
      simp [arithmeticStep, realToNatKernel, hh, h60, h64, rr1]]
    rw [show arithmeticStep realToNatKernel {s with pc := 13, rr := rr1} =
      {s with pc := 14, nr := nr1, rr := rr1} from by
      simp [arithmeticStep, realToNatKernel, hh, h40, h18, nr1]]
    rw [show arithmeticStep realToNatKernel {s with pc := 14, nr := nr1, rr := rr1} =
      {s with pc := 15, nr := nr1, rr := rr1} from by
      simp [arithmeticStep, realToNatKernel, hh, h17_1, h0_1]]
    rw [show arithmeticStep realToNatKernel {s with pc := 15, nr := nr1, rr := rr1} =
      {s with pc := 16, nr := nr2, rr := rr1} from by
      simp [arithmeticStep, realToNatKernel, hh, h17_1, h16_1, nr2]]
    simp [arithmeticStep, realToNatKernel, hh]
  change (arithmeticStep realToNatKernel)^[6] s = _ at hrun
  rw [hrun]
  refine ⟨rfl, hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [nr2, nr1, h0]
  · simp [nr2, nr1, h16]
  · simp [nr2]
  · simp [nr2, nr1]
  · simp [rr1, Nat.cast_sub hle]
  · intro r hr; simp [nr2, nr1, Function.update_apply]; split_ifs <;> omega
  · intro r hr60 _; simp [rr1, hr60]

private theorem realToNat_branch_succ_skip (s : ArithmeticState)
    (i rem pow2 acc : ℕ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h40 : s.nr 40 = acc) (h17 : s.nr 17 = i + 1)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1)
    (h60 : s.rr 60 = (rem : ℝ)) (h64 : s.rr 64 = (pow2 : ℝ))
    (hlt : rem < pow2) :
    let a := (arithmeticStep realToNatKernel)^[4] s
    a.pc = 3 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = i ∧ a.nr 40 = acc ∧ a.rr 60 = (rem : ℝ) ∧
    (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hgtR : ¬ s.rr 64 ≤ s.rr 60 := by
    rw [h64, h60]; exact not_le.mpr (Nat.cast_lt.mpr hlt)
  let nr1 := Function.update s.nr 17 i
  have hrun : (arithmeticStep realToNatKernel)^[4] s = {s with pc := 3, nr := nr1} := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [show arithmeticStep realToNatKernel s = {s with pc := 14} from by
      simp [arithmeticStep, realToNatKernel, hpc, hh, hgtR]]
    rw [show arithmeticStep realToNatKernel {s with pc := 14} = {s with pc := 15} from by
      simp [arithmeticStep, realToNatKernel, hh, h17, h0]]
    rw [show arithmeticStep realToNatKernel {s with pc := 15} =
      {s with pc := 16, nr := nr1} from by
      simp [arithmeticStep, realToNatKernel, hh, h17, h16, nr1]]
    simp [arithmeticStep, realToNatKernel, hh]
  change (arithmeticStep realToNatKernel)^[4] s = _ at hrun
  rw [hrun]
  refine ⟨rfl, hh, ?_, ?_, ?_, ?_, h60, ?_, fun _ _ _ => rfl, rfl, rfl⟩
  · simp [nr1, h0]
  · simp [nr1, h16]
  · simp [nr1]
  · simp [nr1, h40]
  · intro r hr; dsimp [nr1]; exact Function.update_of_ne (by omega) _ _

theorem _root_.solution (i rem acc : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 3) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1) (h17 : s.nr 17 = i)
    (h40 : s.nr 40 = acc) (h60 : s.rr 60 = (rem : ℝ))
    (hrem : rem < 2 ^ (i + 1)) :
    ∃ steps ≤ (i + 1) * (5 * i + 10),
      let a := (arithmeticStep realToNatKernel)^[steps] s
      a.pc = 17 ∧ a.halted = false ∧
      a.nr 40 = acc + rem ∧
      (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  induction i generalizing rem acc s with
  | zero =>
    have hx0 : rem = 0 ∨ rem = 1 := by simp at hrem; omega
    have hpre := realToNat_iter_head 0 acc (rem : ℝ) s hpc hh h0 h16 h17 h40 h60
    set s1 := (arithmeticStep realToNatKernel)^[3] s
    have hin := realToNat_inner_loop 0 1 s1 hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
      hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 (by simpa using hpre.2.2.2.2.2.2.2.2.2.1)
    set s2 := (arithmeticStep realToNatKernel)^[5 * 0 + 1] s1
    have h18_2 : s2.nr 18 = 1 := by simpa [s2] using hin.2.2.1
    have h64_2 : s2.rr 64 = 1 := by simpa [s2] using hin.2.2.2.1
    have h40_2 : s2.nr 40 = acc := (hin.2.2.2.2.1 40 (by omega) (by omega)).trans hpre.2.2.2.2.2.1
    have h17_2 : s2.nr 17 = 0 := (hin.2.2.2.2.1 17 (by omega) (by omega)).trans hpre.2.2.2.2.1
    have h0_2 : s2.nr 0 = 0 := (hin.2.2.2.2.1 0 (by omega) (by omega)).trans hpre.2.2.1
    have h60_2 : s2.rr 60 = (rem : ℝ) := (hin.2.2.2.2.2.1 60 (by omega)).trans hpre.2.2.2.2.2.2.2.2.1
    rcases hx0 with rfl | rfl
    · have hbr := realToNat_branch_zero_skip s2 acc hin.1 hin.2.1 h40_2 h17_2 h0_2
        (by simpa using h60_2) h64_2
      refine ⟨2 + ((5 * 0 + 1) + 3), by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      refine ⟨hbr.1, hbr.2.1, hbr.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro r hr
        exact (hbr.2.2.2.1 r hr).trans ((hin.2.2.2.2.1 r (by omega) (by omega)).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr))
      · intro r hr60 hr64
        exact (hbr.2.2.2.2.1 r hr60 hr64).trans ((hin.2.2.2.2.2.1 r hr64).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r hr60 hr64))
      · exact hbr.2.2.2.2.2.1.trans (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1)
      · exact hbr.2.2.2.2.2.2.trans (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2)
    · have hbr := realToNat_branch_zero_take s2 acc hin.1 hin.2.1 h18_2 h40_2 h17_2 h0_2
        (by simpa using h60_2) h64_2
      refine ⟨4 + ((5 * 0 + 1) + 3), by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      refine ⟨hbr.1, hbr.2.1, hbr.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro r hr
        exact (hbr.2.2.2.1 r hr).trans ((hin.2.2.2.2.1 r (by omega) (by omega)).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr))
      · intro r hr60 hr64
        exact (hbr.2.2.2.2.1 r hr60 hr64).trans ((hin.2.2.2.2.2.1 r hr64).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r hr60 hr64))
      · exact hbr.2.2.2.2.2.1.trans (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1)
      · exact hbr.2.2.2.2.2.2.trans (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2)
  | succ i ih =>
    have hpre := realToNat_iter_head (i + 1) acc (rem : ℝ) s hpc hh h0 h16 h17 h40 h60
    set s1 := (arithmeticStep realToNatKernel)^[3] s
    have hin := realToNat_inner_loop (i + 1) 1 s1 hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
      hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 (by simpa using hpre.2.2.2.2.2.2.2.2.2.1)
    set sin := (arithmeticStep realToNatKernel)^[5 * (i + 1) + 1] s1
    have h18_in : sin.nr 18 = 2 ^ (i + 1) := by simpa [sin] using hin.2.2.1
    have h64_in : sin.rr 64 = ((2 ^ (i + 1) : ℕ) : ℝ) := by simpa [sin] using hin.2.2.2.1
    have h0_in : sin.nr 0 = 0 := (hin.2.2.2.2.1 0 (by omega) (by omega)).trans hpre.2.2.1
    have h16_in : sin.nr 16 = 1 := (hin.2.2.2.2.1 16 (by omega) (by omega)).trans hpre.2.2.2.1
    have h17_in : sin.nr 17 = i + 1 := (hin.2.2.2.2.1 17 (by omega) (by omega)).trans hpre.2.2.2.2.1
    have h40_in : sin.nr 40 = acc := (hin.2.2.2.2.1 40 (by omega) (by omega)).trans hpre.2.2.2.2.2.1
    have h60_in : sin.rr 60 = (rem : ℝ) := (hin.2.2.2.2.2.1 60 (by omega)).trans hpre.2.2.2.2.2.2.2.2.1
    by_cases hle : 2 ^ (i + 1) ≤ rem
    · have hafter := realToNat_branch_succ_take sin i rem (2 ^ (i + 1)) acc
        hin.1 hin.2.1 h18_in h40_in h17_in h0_in h16_in h60_in h64_in hle
      set s2 := (arithmeticStep realToNatKernel)^[6] sin
      have hrem' : rem - 2 ^ (i + 1) < 2 ^ (i + 1) := by rw [pow_succ'] at hrem; omega
      obtain ⟨krec, hkrec, hpcR, hhR, h40R, hnrR, hrrR, hnmR, hrmR⟩ :=
        ih (rem - 2 ^ (i + 1)) (acc + 2 ^ (i + 1)) s2
          hafter.1 hafter.2.1 hafter.2.2.1 hafter.2.2.2.1 hafter.2.2.2.2.1
          hafter.2.2.2.2.2.1 hafter.2.2.2.2.2.2.1 hrem'
      refine ⟨krec + (6 + ((5 * (i + 1) + 1) + 3)), ?_, ?_⟩
      · have hbound : (i + 1) * (5 * i + 10) + (5 * (i + 1) + 10) ≤
            (i + 1 + 1) * (5 * (i + 1) + 10) := by
          rw [Nat.add_mul (i + 1) 1, Nat.one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) le_rfl
        omega
      · rw [Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply]
        refine ⟨hpcR, hhR, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h40R]; omega
        · intro r hr
          exact (hnrR r hr).trans ((hafter.2.2.2.2.2.2.2.1 r hr).trans
            ((hin.2.2.2.2.1 r (by omega) (by omega)).trans (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr)))
        · intro r hr60 hr64
          exact (hrrR r hr60 hr64).trans ((hafter.2.2.2.2.2.2.2.2.1 r hr60 hr64).trans
            ((hin.2.2.2.2.2.1 r hr64).trans (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r hr60 hr64)))
        · exact hnmR.trans (hafter.2.2.2.2.2.2.2.2.2.1.trans
            (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1))
        · exact hrmR.trans (hafter.2.2.2.2.2.2.2.2.2.2.trans
            (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2))
    · have hlt : rem < 2 ^ (i + 1) := by omega
      have hafter := realToNat_branch_succ_skip sin i rem (2 ^ (i + 1)) acc
        hin.1 hin.2.1 h40_in h17_in h0_in h16_in h60_in h64_in hlt
      set s2 := (arithmeticStep realToNatKernel)^[4] sin
      obtain ⟨krec, hkrec, hpcR, hhR, h40R, hnrR, hrrR, hnmR, hrmR⟩ :=
        ih rem acc s2 hafter.1 hafter.2.1 hafter.2.2.1 hafter.2.2.2.1 hafter.2.2.2.2.1
          hafter.2.2.2.2.2.1 hafter.2.2.2.2.2.2.1 hlt
      refine ⟨krec + (4 + ((5 * (i + 1) + 1) + 3)), ?_, ?_⟩
      · have hbound : (i + 1) * (5 * i + 10) + (5 * (i + 1) + 8) ≤
            (i + 1 + 1) * (5 * (i + 1) + 10) := by
          rw [Nat.add_mul (i + 1) 1, Nat.one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
        omega
      · rw [Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply]
        refine ⟨hpcR, hhR, h40R, ?_, ?_, ?_, ?_⟩
        · intro r hr
          exact (hnrR r hr).trans ((hafter.2.2.2.2.2.2.2.1 r hr).trans
            ((hin.2.2.2.2.1 r (by omega) (by omega)).trans (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr)))
        · intro r hr60 hr64
          exact (hrrR r hr60 hr64).trans ((hafter.2.2.2.2.2.2.2.2.1 r hr60 hr64).trans
            ((hin.2.2.2.2.2.1 r hr64).trans (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r hr60 hr64)))
        · exact hnmR.trans (hafter.2.2.2.2.2.2.2.2.2.1.trans
            (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1))
        · exact hrmR.trans (hafter.2.2.2.2.2.2.2.2.2.2.trans
            (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2))

end AdaptiveRefresh.Main.RAMImplementation


