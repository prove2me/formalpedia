-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_rate_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:57:49.836925+00:00
-- url     : https://prove2.me/submissions/25fcf1a5-3ca1-4973-b435-c4f5fa05a9d0

import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic
import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation.RateDispatch
private abbrev log2Kernel_correct := ram_rate_arithmetic.1
private abbrev natToRealKernel_correct := ram_rate_arithmetic.2
def arithmeticAt (offset : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := offset + s.pc}

private theorem arithAt_zero_rate {s : ArithmeticState} {off : ℕ} (h : s.pc = off) :
    arithmeticAt off {s with pc := 0} = s := by
  cases s; simp [arithmeticAt] at h ⊢; exact h.symm

private theorem ratePreLog2_correct (m Δ : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h15 : s.nr 15 = Δ) (h111 : s.nr 111 = m) :
    ∃ steps ≤ 5,
      let a := (arithmeticStep ratePreLog2Code)^[steps] s
      a.pc = 6 ∧ a.halted = false ∧ a.nr 0 = 0 ∧
      a.nr 14 = Δ ∧ a.nr 15 = max 2 m ∧
      (∀ r, r < 14 ∨ 17 ≤ r → a.nr r = s.nr r) ∧
      a.rr = s.rr ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  by_cases hm : 2 ≤ m
  · have hmax : max 2 m = m := max_eq_right hm
    refine ⟨5, by omega, ?_⟩
    have hrun : (arithmeticStep ratePreLog2Code)^[5] s =
        {s with
          pc := 6
          nr := Function.update (Function.update (Function.update s.nr 14 Δ) 16 2) 15 m} := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      simp [arithmeticStep, ratePreLog2Code, hpc, hh, h0, h15, h111, hm]
    change _ = _ at hrun
    rw [hrun]
    refine ⟨rfl, hh, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply]
    · simp [Function.update_apply, hmax]
    · intro r hr; simp [Function.update_apply]; split_ifs <;> omega
  · have hmax : max 2 m = 2 := max_eq_left (by omega)
    refine ⟨4, by omega, ?_⟩
    have hrun : (arithmeticStep ratePreLog2Code)^[4] s =
        {s with
          pc := 6
          nr := Function.update (Function.update (Function.update s.nr 14 Δ) 16 2) 15 2} := by
      simp [Function.iterate_succ_apply', arithmeticStep, ratePreLog2Code, hpc, hh, h0, h15, h111,
        (by omega : ¬ 2 ≤ m)]
    change _ = _ at hrun
    rw [hrun]
    refine ⟨rfl, hh, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply]
    · simp [Function.update_apply, hmax]
    · intro r hr; simp [Function.update_apply]; split_ifs <;> omega

private theorem rateMid_correct (Δ logM : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h14 : s.nr 14 = Δ) (h16 : s.nr 16 = logM) (h60 : s.rr 60 = (logM : ℝ)) :
    let a := (arithmeticStep rateMidCode)^[5] s
    a.pc = 5 ∧ a.halted = false ∧ a.nr 0 = 0 ∧
    a.nr 13 = logM ∧ a.nr 15 = Δ ∧ a.rr 62 = (1 + (logM : ℝ)) ^ 2 ∧
    (∀ r, r < 13 ∨ r = 14 ∨ 16 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 61 → r ≠ 62 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  let nr1 := Function.update (Function.update s.nr 15 Δ) 13 logM
  let rr1 := Function.update (Function.update s.rr 61 1) 62 ((1 + (logM : ℝ)) * (1 + (logM : ℝ)))
  have hrun : (arithmeticStep rateMidCode)^[5] s = {s with pc := 5, nr := nr1, rr := rr1} := by
    simp [Function.iterate_succ_apply', arithmeticStep, rateMidCode, hpc, hh, h0, h14, h16, h60,
      nr1, rr1, Function.update_apply]
  change _ = _ at hrun
  rw [hrun]
  refine ⟨rfl, hh, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [nr1, h0]
  · simp [nr1]
  · simp [nr1]
  · simp [rr1]; ring
  · intro r hr; simp [nr1, Function.update_apply]; split_ifs <;> omega
  · intro r hr61 hr62; simp [rr1, hr61, hr62]

private theorem rate_placed_mid (K : ℕ) :
    placedArithBlock (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6)) rateMidCode
      (natToRealKernel.map (relocateArithmetic 22) ++
        (ratePostCode K).map (relocateArithmetic 39)) =
      budgetRateKernel K := by
  have hlen : (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6)).length = 17 := rfl
  have hmap : rateMidCode.map (relocateArithmetic 17) = rateMidCode := by
    simp [rateMidCode, relocateArithmetic]
  rw [placedArithBlock, hlen, hmap, budgetRateKernel]
  simp only [List.append_assoc]

private theorem ratePost_correct (K m Δ : ℕ) (η : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (hΔ : 0 < Δ) (hη : 0 < η)
    (h45 : s.rr 45 = η) (h60 : s.rr 60 = (Δ : ℝ))
    (h62 : s.rr 62 = (1 + ((max 2 m).log2 : ℝ)) ^ 2) :
    ∃ steps ≤ 10,
      let a := (arithmeticStep (ratePostCode K))^[steps] s
      let p := budgetSamplingRate K m η (Δ : ℝ)
      a.pc = 11 ∧ a.halted = false ∧ a.rr 40 = p ∧ a.rr 20 = p⁻¹ ∧
      a.nr = s.nr ∧ (∀ r, 70 ≤ r → a.rr r = s.rr r) ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  let raw : ℝ := 10 ^ 4 * (K : ℝ) * (Δ : ℝ)⁻¹ * η⁻¹ ^ 2 * (1 + ((max 2 m).log2 : ℝ)) ^ 2
  have hΔR : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ.ne'
  have hηR : η ≠ 0 := hη.ne'
  have hraw' : 10000 * (K : ℝ) / (Δ : ℝ) / (η * η) *
      (1 + ((max 2 m).log2 : ℝ)) ^ 2 = raw := by
    dsimp [raw]
    field_simp
    ring
  have hdiv1 : (1 : ℝ) / 1 = 1 := div_one 1
  by_cases hle1 : (1 : ℝ) ≤ raw
  · have hp_eq : budgetSamplingRate K m η (Δ : ℝ) = 1 := min_eq_left hle1
    refine ⟨10, by omega, ?_⟩
    let rr1 := Function.update (Function.update (Function.update (Function.update (Function.update
      s.rr 61 (10000 * (K : ℝ))) 63 (10000 * (K : ℝ) / Δ)) 61 (η * η)) 63 raw) 61 1
    let rr2 := Function.update (Function.update rr1 40 1) 20 1
    have hrunA : (arithmeticStep (ratePostCode K))^[7] s = {s with pc := 7, rr := rr1} := by
      simp [Function.iterate_succ_apply', arithmeticStep, ratePostCode, hpc, hh, h45, h60, h62,
        hraw', hle1]
      rfl
    have hrun : (arithmeticStep (ratePostCode K))^[10] s =
        {s with pc := 11, rr := rr2} := by
      rw [show (10 : ℕ) = 3 + 7 by rfl, Function.iterate_add_apply, hrunA]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      have hr61 : rr1 61 = 1 := by simp [rr1]
      simp [arithmeticStep, ratePostCode, hh, hr61, hdiv1]
      rfl
    change _ = _ at hrun
    rw [hrun]
    refine ⟨rfl, hh, ?_, ?_, rfl, ?_, rfl, rfl⟩
    · simp [rr2, hp_eq]
    · simp [rr2, hp_eq]
    · intro r hr
      simp [rr2, rr1, Function.update_of_ne (by omega : r ≠ 20),
        Function.update_of_ne (by omega : r ≠ 40),
        Function.update_of_ne (by omega : r ≠ 61),
        Function.update_of_ne (by omega : r ≠ 63)]
  · have hlt1 : raw < 1 := lt_of_not_ge hle1
    have hp_eq : budgetSamplingRate K m η (Δ : ℝ) = raw := min_eq_right hlt1.le
    refine ⟨9, by omega, ?_⟩
    let rr1 := Function.update (Function.update (Function.update (Function.update (Function.update
      s.rr 61 (10000 * (K : ℝ))) 63 (10000 * (K : ℝ) / Δ)) 61 (η * η)) 63 raw) 61 1
    let rr2 := Function.update (Function.update rr1 40 raw) 20 raw⁻¹
    have hrunA : (arithmeticStep (ratePostCode K))^[7] s = {s with pc := 9, rr := rr1} := by
      simp [Function.iterate_succ_apply', arithmeticStep, ratePostCode, hpc, hh, h45, h60, h62,
        hraw', hle1]
      rfl
    have hrun : (arithmeticStep (ratePostCode K))^[9] s =
        {s with pc := 11, rr := rr2} := by
      rw [show (9 : ℕ) = 2 + 7 by rfl, Function.iterate_add_apply, hrunA]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      have hr61 : rr1 61 = 1 := by simp [rr1]
      have hr63 : rr1 63 = raw := by simp [rr1, Function.update_apply]
      simp [arithmeticStep, ratePostCode, hh, hr61, hr63, mul_one]
      rfl
    change _ = _ at hrun
    rw [hrun]
    refine ⟨rfl, hh, ?_, ?_, rfl, ?_, rfl, rfl⟩
    · simp [rr2, hp_eq]
    · simp [rr2, hp_eq, one_div]
    · intro r hr
      simp [rr2, rr1, Function.update_of_ne (by omega : r ≠ 20),
        Function.update_of_ne (by omega : r ≠ 40),
        Function.update_of_ne (by omega : r ≠ 61),
        Function.update_of_ne (by omega : r ≠ 63)]

private theorem rate_placed_ntr (K : ℕ) :
    placedArithBlock
      (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++ rateMidCode)
      natToRealKernel
      ((ratePostCode K).map (relocateArithmetic 39)) =
      budgetRateKernel K := by
  have hlen : (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++ rateMidCode).length = 22 := rfl
  rw [placedArithBlock, hlen, budgetRateKernel]

private theorem rate_placed_log2 (K : ℕ) :
    placedArithBlock ratePreLog2Code log2Kernel
      (rateMidCode ++ natToRealKernel.map (relocateArithmetic 22) ++
        (ratePostCode K).map (relocateArithmetic 39)) =
      budgetRateKernel K := by
  simp only [placedArithBlock, budgetRateKernel, ratePreLog2Code,
    List.length_cons, List.length_nil, List.append_assoc]

private theorem placed_arith_get (beforeCode code suffix : List ArithmeticInstruction)
    (i : ℕ) (hi : i < code.length) :
    (placedArithBlock beforeCode code suffix)[beforeCode.length + i]? =
      some (relocateArithmetic beforeCode.length code[i]) := by
  unfold placedArithBlock
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show beforeCode.length + i - beforeCode.length = i by omega]
  rw [List.getElem?_append_left (show i < (code.map _).length by simpa using hi),
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

private theorem placed_arith_step (beforeCode code suffix : List ArithmeticInstruction)
    (a : ArithmeticState) (hi : a.pc < code.length) (hh : a.halted = false) :
    arithmeticStep (placedArithBlock beforeCode code suffix) (arithmeticAt beforeCode.length a) =
      arithmeticAt beforeCode.length (arithmeticStep code a) := by
  have hcode := placed_arith_get beforeCode code suffix a.pc hi
  have hc := List.getElem?_eq_getElem (l := code) hi
  cases h : code[a.pc] <;>
    simp [arithmeticStep, arithmeticAt, relocateArithmetic, hh, hcode, hc, h, Nat.add_assoc]
  all_goals split <;> rfl

theorem placed_arith_iterate (beforeCode code suffix : List ArithmeticInstruction)
    (k : ℕ) (a : ArithmeticState)
    (hrunning : ((arithmeticStep code)^[k] a).halted = false) :
    (arithmeticStep (placedArithBlock beforeCode code suffix))^[k]
        (arithmeticAt beforeCode.length a) =
      arithmeticAt beforeCode.length ((arithmeticStep code)^[k] a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (arithmeticStep code)^[k] a
    have ht : arithmeticStep code v = (arithmeticStep code)^[k + 1] a :=
      (Function.iterate_succ_apply' _ _ _).symm
    have hz : (arithmeticStep code v).halted = false := by rw [ht]; exact hrunning
    have hv : v.halted = false := by
      cases h : v.halted with
      | false => rfl
      | true => simp [arithmeticStep, h] at hz
    have hfit : v.pc < code.length := by
      by_contra h
      have hget : code[v.pc]? = none := List.getElem?_eq_none (by omega)
      simp [arithmeticStep, hv, hget] at hz
    rw [Function.iterate_succ_apply', ih hv,
      placed_arith_step beforeCode code suffix v hfit hv]
    simp [v, Function.iterate_succ_apply']

private theorem rate_placed_post (K : ℕ) :
    placedArithBlock
      (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++
        rateMidCode ++ natToRealKernel.map (relocateArithmetic 22))
      (ratePostCode K) [] =
      budgetRateKernel K := by
  have hlen : (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++
      rateMidCode ++ natToRealKernel.map (relocateArithmetic 22)).length = 39 := rfl
  rw [placedArithBlock, hlen, budgetRateKernel]
  simp only [List.append_nil, List.append_assoc]

theorem budgetRateKernel_correct (K m Δ : ℕ) (η : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h15 : s.nr 15 = Δ) (h111 : s.nr 111 = m) (h45 : s.rr 45 = η)
    (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ max 2 m) (hη : 0 < η) :
    ∃ steps ≤ 6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) * (5 * (max 2 m).log2 + 10) + 28,
      let a := (arithmeticStep (budgetRateKernel K))^[steps] s
      let p := budgetSamplingRate K m η (Δ : ℝ)
      a.pc = 50 ∧ a.halted = false ∧ a.rr 40 = p ∧ a.rr 20 = p⁻¹ ∧
      (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, 70 ≤ r → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  -- Step 1: ratePreLog2Code (at offset 0)
  obtain ⟨k1, hk1, hpc1, hh1, h0_1, h14_1, h15_1, hnr1, hrr1, hnm1, hrm1⟩ :=
    ratePreLog2_correct m Δ s hpc hh h0 h15 h111
  have h1_placed := placed_arith_iterate [] ratePreLog2Code
    (log2Kernel.map (relocateArithmetic 6) ++ rateMidCode ++
      natToRealKernel.map (relocateArithmetic 22) ++ (ratePostCode K).map (relocateArithmetic 39))
    k1 s hh1
  have hblk1 : placedArithBlock [] ratePreLog2Code
      (log2Kernel.map (relocateArithmetic 6) ++ rateMidCode ++
        natToRealKernel.map (relocateArithmetic 22) ++
        (ratePostCode K).map (relocateArithmetic 39)) = budgetRateKernel K := by
    simp only [placedArithBlock, budgetRateKernel, List.nil_append, List.length_nil,
      List.append_assoc]
    have hmap : ratePreLog2Code.map (relocateArithmetic 0) = ratePreLog2Code := by
      simp [ratePreLog2Code, relocateArithmetic]
    rw [hmap]
  have hzero_s : arithmeticAt (([] : List ArithmeticInstruction).length) s = s := by
    cases s; simp [arithmeticAt]
  rw [hblk1, hzero_s] at h1_placed
  set s1 := (arithmeticStep (budgetRateKernel K))^[k1] s
  have hs1_pc : s1.pc = 6 := by rw [h1_placed]; simp only [arithmeticAt, List.length_nil, Nat.zero_add, hpc1]
  have hs1_hh : s1.halted = false := by rw [h1_placed]; exact hh1
  have hs1_0 : s1.nr 0 = 0 := by rw [h1_placed]; exact h0_1
  have hs1_14 : s1.nr 14 = Δ := by rw [h1_placed]; exact h14_1
  have hs1_15 : s1.nr 15 = max 2 m := by rw [h1_placed]; exact h15_1
  have hs1_nr : ∀ r, r < 14 ∨ 17 ≤ r → s1.nr r = s.nr r := by
    intro r hr; rw [h1_placed]; exact hnr1 r hr
  have hs1_rr : s1.rr = s.rr := by rw [h1_placed]; exact hrr1
  have hs1_nm : s1.nm = s.nm := by rw [h1_placed]; exact hnm1
  have hs1_rm : s1.rm = s.rm := by rw [h1_placed]; exact hrm1
  -- Step 2: log2Kernel at offset 6
  obtain ⟨k2, hk2, hpc2, hh2, h16_2, h60_2, hnr2, hrr2, hnm2, hrm2⟩ :=
    log2Kernel_correct (max 2 m) (by omega) {s1 with pc := 0} rfl hs1_hh hs1_0 hs1_15
  have h2_placed := placed_arith_iterate ratePreLog2Code log2Kernel
    (rateMidCode ++ natToRealKernel.map (relocateArithmetic 22) ++
      (ratePostCode K).map (relocateArithmetic 39))
    k2 {s1 with pc := 0} hh2
  have hlen6 : ratePreLog2Code.length = 6 := rfl
  rw [rate_placed_log2, hlen6, arithAt_zero_rate hs1_pc] at h2_placed
  set s2 := (arithmeticStep (budgetRateKernel K))^[k2] s1
  have hs2_pc : s2.pc = 17 := by rw [h2_placed]; simp only [arithmeticAt, hlen6, hpc2]
  have hs2_hh : s2.halted = false := by rw [h2_placed]; exact hh2
  have hs2_nr : ∀ r, r < 16 ∨ 20 ≤ r → s2.nr r = s1.nr r := by
    intro r hr; rw [h2_placed]; exact hnr2 r hr
  have hs2_rr : ∀ r, r ≠ 60 → r ≠ 61 → s2.rr r = s1.rr r := by
    intro r hr60 hr61; rw [h2_placed]; exact hrr2 r hr60 hr61
  have hs2_16 : s2.nr 16 = (max 2 m).log2 := by rw [h2_placed]; exact h16_2
  have hs2_60 : s2.rr 60 = ((max 2 m).log2 : ℝ) := by rw [h2_placed]; exact h60_2
  have hs2_nm : s2.nm = s1.nm := by rw [h2_placed]; exact hnm2
  have hs2_rm : s2.rm = s1.rm := by rw [h2_placed]; exact hrm2
  -- Step 3: rateMidCode at offset 17
  have hs2_0 : s2.nr 0 = 0 := (hs2_nr 0 (by omega)).trans hs1_0
  have hs2_14 : s2.nr 14 = Δ := (hs2_nr 14 (by omega)).trans hs1_14
  obtain ⟨hpc3, hh3, h0_3, h13_3, h15_3, h62_3, hnr3, hrr3, hnm3, hrm3⟩ :=
    rateMid_correct Δ (max 2 m).log2 {s2 with pc := 0} rfl hs2_hh hs2_0 hs2_14 hs2_16 hs2_60
  have h3_placed := placed_arith_iterate (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6))
    rateMidCode
    (natToRealKernel.map (relocateArithmetic 22) ++ (ratePostCode K).map (relocateArithmetic 39))
    5 {s2 with pc := 0} hh3
  have hlen17 : (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6)).length = 17 := rfl
  rw [rate_placed_mid, hlen17, arithAt_zero_rate hs2_pc] at h3_placed
  set s3 := (arithmeticStep (budgetRateKernel K))^[5] s2
  have hs3_pc : s3.pc = 22 := by rw [h3_placed]; simp only [arithmeticAt, hlen17, hpc3]
  have hs3_hh : s3.halted = false := by rw [h3_placed]; exact hh3
  have hs3_nr : ∀ r, r < 13 ∨ r = 14 ∨ 16 ≤ r → s3.nr r = s2.nr r := by
    intro r hr; rw [h3_placed]; exact hnr3 r hr
  have hs3_rr : ∀ r, r ≠ 61 → r ≠ 62 → s3.rr r = s2.rr r := by
    intro r hr61 hr62; rw [h3_placed]; exact hrr3 r hr61 hr62
  have hs3_0 : s3.nr 0 = 0 := by rw [h3_placed]; exact h0_3
  have hs3_13 : s3.nr 13 = (max 2 m).log2 := by rw [h3_placed]; exact h13_3
  have hs3_15 : s3.nr 15 = Δ := by rw [h3_placed]; exact h15_3
  have hs3_62 : s3.rr 62 = (1 + ((max 2 m).log2 : ℝ)) ^ 2 := by rw [h3_placed]; exact h62_3
  have hs3_nm : s3.nm = s2.nm := by rw [h3_placed]; exact hnm3
  have hs3_rm : s3.rm = s2.rm := by rw [h3_placed]; exact hrm3
  -- Step 4: natToRealKernel at offset 22
  have hΔ_pow : Δ < 2 ^ ((max 2 m).log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact hΔm.trans_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (max 2 m))
  obtain ⟨k4, hk4, hpc4, hh4, h60_4, hnr4, hrr4, hnm4, hrm4⟩ :=
    natToRealKernel_correct (max 2 m).log2 Δ {s3 with pc := 0} rfl hs3_hh hs3_0 hs3_13 hs3_15 hΔ_pow
  have h4_placed := placed_arith_iterate
    (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++ rateMidCode) natToRealKernel
    ((ratePostCode K).map (relocateArithmetic 39))
    k4 {s3 with pc := 0} hh4
  have hlen22 : (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++ rateMidCode).length = 22 := rfl
  rw [rate_placed_ntr, hlen22, arithAt_zero_rate hs3_pc] at h4_placed
  set s4 := (arithmeticStep (budgetRateKernel K))^[k4] s3
  have hs4_pc : s4.pc = 39 := by rw [h4_placed]; simp only [arithmeticAt, hlen22, hpc4]
  have hs4_hh : s4.halted = false := by rw [h4_placed]; exact hh4
  have hs4_nr : ∀ r, r < 15 ∨ 20 ≤ r → s4.nr r = s3.nr r := by
    intro r hr; rw [h4_placed]; exact hnr4 r hr
  have hs4_rr : ∀ r, r ≠ 60 → r ≠ 64 → s4.rr r = s3.rr r := by
    intro r hr60 hr64; rw [h4_placed]; exact hrr4 r hr60 hr64
  have hs4_60 : s4.rr 60 = (Δ : ℝ) := by rw [h4_placed]; exact h60_4
  have hs4_nm : s4.nm = s3.nm := by rw [h4_placed]; exact hnm4
  have hs4_rm : s4.rm = s3.rm := by rw [h4_placed]; exact hrm4
  -- Step 5: ratePostCode at offset 39
  have hs4_45 : s4.rr 45 = η := by
    rw [hs4_rr 45 (by omega) (by omega), hs3_rr 45 (by omega) (by omega),
      hs2_rr 45 (by omega) (by omega), congrFun hs1_rr 45, h45]
  have hs4_62 : s4.rr 62 = (1 + ((max 2 m).log2 : ℝ)) ^ 2 := by
    rw [hs4_rr 62 (by omega) (by omega), hs3_62]
  obtain ⟨k5, hk5, hpc5, hh5, h40_5, h20_5, hnr5, hrr5, hnm5, hrm5⟩ :=
    ratePost_correct K m Δ η {s4 with pc := 0} rfl hs4_hh hΔ hη hs4_45 hs4_60 hs4_62
  have h5_placed := placed_arith_iterate
    (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++
      rateMidCode ++ natToRealKernel.map (relocateArithmetic 22))
    (ratePostCode K) [] k5 {s4 with pc := 0} hh5
  have hlen39 : (ratePreLog2Code ++ log2Kernel.map (relocateArithmetic 6) ++
      rateMidCode ++ natToRealKernel.map (relocateArithmetic 22)).length = 39 := rfl
  rw [rate_placed_post, hlen39, arithAt_zero_rate hs4_pc] at h5_placed
  set s5 := (arithmeticStep (budgetRateKernel K))^[k5] s4
  have hseq : (arithmeticStep (budgetRateKernel K))^[k5 + (k4 + (5 + (k2 + k1)))] s = s5 := by
    rw [Function.iterate_add_apply]; congr 1
    rw [Function.iterate_add_apply]; congr 1
    rw [Function.iterate_add_apply]; congr 1
    rw [Function.iterate_add_apply]
  refine ⟨k5 + (k4 + (5 + (k2 + k1))), by omega, ?_⟩
  dsimp only; rw [hseq, h5_placed]
  refine ⟨by simp [arithmeticAt, hlen39, hpc5], hh5, h40_5, h20_5, ?_, ?_,
    hnm5.trans (hs4_nm.trans (hs3_nm.trans (hs2_nm.trans hs1_nm))),
    hrm5.trans (hs4_rm.trans (hs3_rm.trans (hs2_rm.trans hs1_rm)))⟩
  · intro r hr
    dsimp only [arithmeticAt]
    rw [congrFun hnr5 r]
    change s4.nr r = s.nr r
    rcases hr with hr13 | hr20
    · exact (hs4_nr r (Or.inl (by omega))).trans ((hs3_nr r (Or.inl hr13)).trans
        ((hs2_nr r (Or.inl (by omega))).trans (hs1_nr r (Or.inl (by omega)))))
    · exact (hs4_nr r (Or.inr hr20)).trans ((hs3_nr r (Or.inr (Or.inr (by omega)))).trans
        ((hs2_nr r (Or.inr hr20)).trans (hs1_nr r (Or.inr (by omega)))))
  · intro r hr70
    exact (hrr5 r hr70).trans (by
      change s4.rr r = s.rr r
      rw [hs4_rr r (by omega) (by omega), hs3_rr r (by omega) (by omega),
        hs2_rr r (by omega) (by omega), congrFun hs1_rr r])

theorem rateDispatch_exact (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) (hp : s.rr 40 = 1) :
    (arithmeticStep rateDispatchKernel)^[2] s =
      {s with pc := 5, rr := Function.update s.rr 61 1} := by
  simp [Function.iterate_succ_apply', arithmeticStep, rateDispatchKernel, hpc,hh,hp]

theorem rateDispatch_sampled (s : ArithmeticState) (p : ℝ) (hpc : s.pc = 0)
    (hh : s.halted = false) (hp : s.rr 40 = p) (hlt : p < 1) :
    (arithmeticStep rateDispatchKernel)^[4] s =
      {s with pc := 4, rr := Function.update (Function.update s.rr 61 1) 40 (1-p)} := by
  simp [Function.iterate_succ_apply', arithmeticStep, rateDispatchKernel, hpc,hh,hp,hlt.not_ge]

theorem budgetRateDispatch_correct (K m D : ℕ) (η : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (hd : s.nr 15 = D) (hm : s.nr 111 = m) (he : s.rr 45 = η)
    (hD : 1 ≤ D) (hDm : D ≤ max 2 m) (hη : 0 < η) :
    let p := budgetSamplingRate K m η D
    ∃ k ≤ 6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) *
      (5 * (max 2 m).log2 + 10) + 32,
      let a := (arithmeticStep (budgetRateDispatch K))^[k] s
      a.pc = (if p = 1 then 55 else 54) ∧ a.halted = false ∧
      a.rr 40 = (if p = 1 then 1 else 1-p) ∧ a.rr 20 = p⁻¹ ∧
      (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  dsimp only
  let p := budgetSamplingRate K m η D
  obtain ⟨k,hk,hret,hr,hp,hw,hn,_,hnm,hrm⟩ :=
    budgetRateKernel_correct K m D η s hpc hh h0 hd hm he hD hDm hη
  let a := (arithmeticStep (budgetRateKernel K))^[k] s
  change a.pc = 50 at hret
  change a.halted = false at hr
  change a.rr 40 = p at hp
  let start := {a with pc := 0}
  have hlen : (budgetRateKernel K).length = 50 := rfl
  have ha : arithmeticAt (budgetRateKernel K).length start = a := by
    simp [start, arithmeticAt, hlen, ← hret]
  have hfirst : (arithmeticStep (budgetRateDispatch K))^[k] s = a := by
    have h := placed_arith_iterate [] (budgetRateKernel K)
      (rateDispatchKernel.map (relocateArithmetic 50)) k s hr
    have hid (l : List ArithmeticInstruction) : l.map (relocateArithmetic 0) = l := by
      induction l with
      | nil => rfl
      | cons x xs ih => cases x <;> simp [relocateArithmetic,ih]
    simpa [placedArithBlock,budgetRateDispatch,hid,arithmeticAt,hlen,a] using h
  by_cases hc : p = 1
  · have hz := rateDispatch_exact start rfl hr (hp.trans hc)
    have hb := placed_arith_iterate (budgetRateKernel K) rateDispatchKernel [] 2 start
      (by rw [hz]; exact hr)
    rw [ha,hz] at hb
    refine ⟨2+k,by omega,?_⟩
    rw [Function.iterate_add_apply,hfirst]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    unfold budgetRateDispatch
    rw [hb]
    simpa [p, arithmeticAt,start,hlen,show budgetSamplingRate K m η D = 1 from hc] using
      (show a.halted = false ∧ a.rr 40 = 1 ∧ a.rr 20 = 1 ∧ (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
        a.nm = s.nm ∧ a.rm = s.rm from ⟨hr,hp.trans hc,by change a.rr 20 = p⁻¹ at hw; simpa [hc] using hw,hn,hnm,hrm⟩)
  · have hp1 : p < 1 := lt_of_le_of_ne (min_le_left _ _) hc
    have hz := rateDispatch_sampled start p rfl hr hp hp1
    have hb := placed_arith_iterate (budgetRateKernel K) rateDispatchKernel [] 4 start
      (by rw [hz]; exact hr)
    rw [ha,hz] at hb
    refine ⟨4+k,by omega,?_⟩
    rw [Function.iterate_add_apply,hfirst]
    unfold budgetRateDispatch
    rw [hb]
    simpa [arithmeticAt,start,hlen,show budgetSamplingRate K m η D ≠ 1 from hc,p] using
      (show a.halted = false ∧ a.rr 20 = p⁻¹ ∧ (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
        a.nm = s.nm ∧ a.rm = s.rm from ⟨hr,hw,hn,hnm,hrm⟩)
end AdaptiveRefresh.Main.RAMImplementation.RateDispatch
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
theorem solution (K m D : ℕ) (η : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (hd : s.nr 15 = D) (hm : s.nr 111 = m) (he : s.rr 45 = η)
    (hD : 1 ≤ D) (hDm : D ≤ max 2 m) (hη : 0 < η) :
    let p := budgetSamplingRate K m η D
    ∃ k ≤ 6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) *
      (5 * (max 2 m).log2 + 10) + 32,
      let a := (arithmeticStep (budgetRateDispatch K))^[k] s
      a.pc = (if p = 1 then 55 else 54) ∧ a.halted = false ∧
      a.rr 40 = (if p = 1 then 1 else 1-p) ∧ a.rr 20 = p⁻¹ ∧
      (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := RateDispatch.budgetRateDispatch_correct K m D η s hpc hh h0 hd hm he hD hDm hη
