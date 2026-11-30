-- Prove2me | solution 1 for CLEDPAudit.mixed_radix_cursor
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:12:14.787758+00:00
-- url     : https://prove2.me/submissions/c8f1e308-0c8c-43ad-a50c-6a36c45b12e3

import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM

/- Mixed-radix address equivalence and run composition reuse earlier checks by Alexander Richard Towell and OpenAI Codex in the Prove2Me contribution workspace. Reused under Apache-2.0. The executable cursor is a supporting implementation lemma for Keigo Oka, Counting Linear Extensions Faster than 2^n, section 3.4 and equation (6). -/

section -- RAMMixedCursor


namespace CountingLinExt33.RAMMixedCursor

open MinrankTW

/-- Registers 0 and 1 contain the digit and radix addresses. Register 2 carries
the input and output carry. Registers 3, 4 and 5 are scratch. -/
def digitBlock (entry : Nat) : List Instr :=
  [.load 3 0, .load 4 1, .add 3 3 2, .sub 5 4 3, .jz 5 (entry + 8),
   .const 2 0, .store 0 3, .jz 2 (entry + 11), .const 3 0, .const 2 1, .store 0 3]

def digitProgram (head tail : List Instr) : List Instr :=
  (head ++ digitBlock head.length) ++ tail

private theorem fetch (head tail : List Instr) (slot : Nat) (hslot : slot < 11) :
    (digitProgram head tail)[head.length + slot]? = (digitBlock head.length)[slot]? := by
  unfold digitProgram
  rw [List.getElem?_append_left (by simpa [digitBlock] using Nat.add_lt_add_left hslot head.length)]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- The exact memory result, including scratch contents, of one digit update. -/
def digitMemory (m : Nat → Nat) : Nat → Nat :=
  let total := m (m 0) + m 2
  let radix := m (m 1)
  Function.update
    (Function.update
      (Function.update
        (Function.update (Function.update m 3 (total % radix)) 4 radix) 5 (radix - total))
      2 (total / radix))
    (m 0) (total % radix)

private theorem total_le_radix (m : Nat → Nat) (hd : m (m 0) < m (m 1)) (hc : m 2 ≤ 1) :
    m (m 0) + m 2 ≤ m (m 1) := by omega

set_option maxHeartbeats 1500000 in
/-- Both branches advance past the block in eight steps. -/
theorem digit_run (head tail : List Instr) (m : Nat → Nat)
    (ha : 6 ≤ m 0) (hr : 6 ≤ m 1) (hd : m (m 0) < m (m 1)) (hc : m 2 ≤ 1) :
    run (digitProgram head tail) ⟨head.length, m⟩ 8 =
      ⟨head.length + 11, digitMemory m⟩ := by
  have hfetch0 := fetch head tail 0 (by decide)
  simp only [Nat.add_zero] at hfetch0
  have htotal := total_le_radix m hd hc
  have hradix : 0 < m (m 1) := by omega
  by_cases h : m (m 1) - (m (m 0) + m 2) = 0
  · have heq : m (m 0) + m 2 = m (m 1) := by omega
    have hmod : (m (m 0) + m 2) % m (m 1) = 0 := by rw [heq, Nat.mod_self]
    have hdiv : (m (m 0) + m 2) / m (m 1) = 1 := by rw [heq, Nat.div_self hradix]
    simp (disch := omega) only [run, step, hfetch0, fetch head tail 1 (by decide),
      fetch head tail 2 (by decide), fetch head tail 3 (by decide), fetch head tail 4 (by decide),
      fetch head tail 8 (by decide), fetch head tail 9 (by decide), fetch head tail 10 (by decide),
      digitBlock, List.getElem?_cons_zero, List.getElem?_cons_succ, Function.update_self,
      Function.update_of_ne, h, if_true, digitMemory, hmod, hdiv]
    congr 1
    funext i
    by_cases h : i < 6
    · interval_cases i <;>
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · by_cases hi : i = m 0
      · rw [hi, Function.update_self, Function.update_self]
      · simp (disch := omega) only [Function.update_of_ne hi, Function.update_of_ne]
  · have hlt : m (m 0) + m 2 < m (m 1) := by omega
    have hmod : (m (m 0) + m 2) % m (m 1) = (m (m 0) + m 2) :=
      Nat.mod_eq_of_lt hlt
    have hdiv : (m (m 0) + m 2) / m (m 1) = 0 := Nat.div_eq_of_lt hlt
    simp (disch := omega) only [run, step, hfetch0, fetch head tail 1 (by decide),
      fetch head tail 2 (by decide), fetch head tail 3 (by decide), fetch head tail 4 (by decide),
      fetch head tail 5 (by decide), fetch head tail 6 (by decide), fetch head tail 7 (by decide),
      digitBlock, List.getElem?_cons_zero, List.getElem?_cons_succ, Function.update_self,
      Function.update_of_ne, h, if_false, eq_self, if_true, digitMemory, hmod, hdiv]
    congr 1
    funext i
    by_cases h : i < 6
    · interval_cases i <;>
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · by_cases hi : i = m 0
      · rw [hi, Function.update_self, Function.update_self]
      · simp (disch := omega) only [Function.update_of_ne hi, Function.update_of_ne]

theorem digitMemory_digit (m : Nat → Nat) :
    digitMemory m (m 0) = (m (m 0) + m 2) % m (m 1) := by
  simp [digitMemory]

theorem digitMemory_carry (m : Nat → Nat) (ha : 6 ≤ m 0) :
    digitMemory m 2 = (m (m 0) + m 2) / m (m 1) := by
  simp (disch := omega) only [digitMemory, Function.update_self, Function.update_of_ne]

theorem digitMemory_frame (m : Nat → Nat) (i : Nat) (hi : i < 2 ∨ 6 ≤ i) (hne : i ≠ m 0) :
    digitMemory m i = m i := by
  simp (disch := omega) only [digitMemory, Function.update_of_ne]

private theorem bits_le {v M : Nat} (h : v ≤ M) : logLen v ≤ logLen M :=
  Nat.add_le_add_right (Nat.size_le_size h) 1

set_option maxHeartbeats 1500000 in
/-- The bound depends only on addresses and values the block actually uses. -/
theorem digit_cost (head tail : List Instr) (m : Nat → Nat) (M : Nat)
    (ha : 6 ≤ m 0) (hr : 6 ≤ m 1) (hd : m (m 0) < m (m 1)) (hc : m 2 ≤ 1)
    (hcode : head.length + 11 ≤ M) (haM : m 0 ≤ M) (hrM : m 1 ≤ M)
    (hval : m (m 1) ≤ M) :
    runCost (digitProgram head tail) ⟨head.length, m⟩ 8 ≤ 8 * (1 + 6 * logLen M) := by
  have hfetch0 := fetch head tail 0 (by decide)
  simp only [Nat.add_zero] at hfetch0
  have ht := total_le_radix m hd hc
  have ha' := bits_le haM
  have hr' := bits_le hrM
  have hv' := bits_le hval
  have hd' := bits_le (by omega : m (m 0) ≤ M)
  have hc' := bits_le (by omega : m 2 ≤ M)
  have ht' := bits_le (by omega : m (m 0) + m 2 ≤ M)
  have hs' := bits_le (by omega : m (m 1) - (m (m 0) + m 2) ≤ M)
  have hj8 := bits_le (by omega : head.length + 8 ≤ M)
  have hj11 := bits_le hcode
  have hmin := bits_le (by omega : 7 ≤ M)
  by_cases h : m (m 1) - (m (m 0) + m 2) = 0 <;>
    simp (disch := omega) only [runCost, stepCost, step, hfetch0, fetch head tail 1 (by decide),
      fetch head tail 2 (by decide), fetch head tail 3 (by decide), fetch head tail 4 (by decide),
      fetch head tail 5 (by decide), fetch head tail 6 (by decide), fetch head tail 7 (by decide),
      fetch head tail 8 (by decide), fetch head tail 9 (by decide), fetch head tail 10 (by decide),
      digitBlock, List.getElem?_cons_zero, List.getElem?_cons_succ, Function.update_self,
      Function.update_of_ne, h, if_true, if_false] <;>
    norm_num [show logLen 0 = 1 by decide, show logLen 1 = 2 by decide,
      show logLen 2 = 3 by decide, show logLen 3 = 3 by decide, show logLen 4 = 4 by decide,
      show logLen 5 = 4 by decide, show logLen 7 = 4 by decide] at * <;> omega

#print axioms digit_run
#print axioms digit_cost
#print axioms digitMemory_frame

end CountingLinExt33.RAMMixedCursor

end

section -- RAMMixedCursorExecComposition


namespace CountingLinExt33.RAMFootprint

open MinrankTW

theorem run_add (prog : List Instr) (c : Config) (t u : ℕ) :
    run prog c (t + u) = run prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, run, ih]

theorem runCost_add (prog : List Instr) (c : Config) (t u : ℕ) :
    runCost prog c (t + u) = runCost prog c t + runCost prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run, runCost]
  | succ t ih => rw [Nat.succ_add, runCost, ih, runCost, run, Nat.add_assoc]

end CountingLinExt33.RAMFootprint

end

section -- RAMMixedCursorLoop


namespace CountingLinExt33.RAMMixedCursor

open MinrankTW CountingLinExt33.RAMFootprint

/-- The pointers in registers 0 and 1 start one past the
rightmost unprocessed address. Registers 6, 7 and 8 hold the number of
coordinates still to process, the constant one and the constant zero. -/
private def cursorEnter (entry : Nat) : List Instr :=
  [.jz 6 (entry + 16), .sub 0 0 7, .sub 1 1 7]

private def cursorBack (entry : Nat) : List Instr :=
  [.sub 6 6 7, .jz 8 entry]

/-- A uniform loop independent of the length and values of the radix array. -/
def cursorBlock (entry : Nat) : List Instr :=
  cursorEnter entry ++ digitBlock (entry + 3) ++ cursorBack entry

def cursorProgram (head tail : List Instr) : List Instr :=
  (head ++ cursorBlock head.length) ++ tail

private theorem cursorFetch (head tail : List Instr) (slot : Nat) (h : slot < 16) :
    (cursorProgram head tail)[head.length + slot]? = (cursorBlock head.length)[slot]? := by
  unfold cursorProgram
  have hLength : (cursorBlock head.length).length = 16 := rfl
  rw [List.getElem?_append_left (by simp only [List.length_append, hLength]; omega)]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private theorem cursorDigitProgram (head tail : List Instr) :
    digitProgram (head ++ cursorEnter head.length) (cursorBack head.length ++ tail) =
      cursorProgram head tail := by
  simp [digitProgram, cursorProgram, cursorBlock, cursorEnter, List.append_assoc]

private def beforeDigit (m : Nat → Nat) : Nat → Nat :=
  Function.update (Function.update m 0 (m 0 - 1)) 1 (m 1 - 1)

private theorem beforeDigit_zero (m : Nat → Nat) : beforeDigit m 0 = m 0 - 1 := by
  simp [beforeDigit]

private theorem beforeDigit_one (m : Nat → Nat) : beforeDigit m 1 = m 1 - 1 := by
  simp [beforeDigit]

private theorem beforeDigit_other (m : Nat → Nat) (i : Nat) (hi : 2 ≤ i) :
    beforeDigit m i = m i := by
  simp (disch := omega) only [beforeDigit, Function.update_of_ne]

private theorem cursorEnter_run (head tail : List Instr) (m : Nat → Nat)
    (hn : m 6 ≠ 0) (hOne : m 7 = 1) :
    run (cursorProgram head tail) ⟨head.length, m⟩ 3 =
      ⟨head.length + 3, beforeDigit m⟩ := by
  have h0 := cursorFetch head tail 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp [run, step, h0, cursorFetch head tail 1 (by decide), cursorFetch head tail 2 (by decide),
    cursorBlock, cursorEnter, hn, hOne, beforeDigit]

private theorem cursorBack_run (head tail : List Instr) (m : Nat → Nat)
    (hOne : m 7 = 1) (hZero : m 8 = 0) :
    run (cursorProgram head tail) ⟨head.length + 14, m⟩ 2 =
      ⟨head.length, Function.update m 6 (m 6 - 1)⟩ := by
  simp [run, step, cursorFetch head tail 14 (by decide), cursorFetch head tail 15 (by decide),
    cursorBlock, cursorEnter, digitBlock, cursorBack, hOne, hZero]

private theorem cursor_advance_digit (head tail : List Instr) (m : Nat → Nat)
    (ha : 9 ≤ m 0 - 1) (hr : 9 ≤ m 1 - 1)
    (hd : m (m 0 - 1) < m (m 1 - 1)) (hc : m 2 ≤ 1) :
    run (cursorProgram head tail) ⟨head.length + 3, beforeDigit m⟩ 8 =
      ⟨head.length + 14, digitMemory (beforeDigit m)⟩ := by
  have hRun := digit_run (head ++ cursorEnter head.length) (cursorBack head.length ++ tail)
    (beforeDigit m)
    (by rw [beforeDigit_zero]; omega) (by rw [beforeDigit_one]; omega)
    (by rw [beforeDigit_zero, beforeDigit_one, beforeDigit_other m _ (by omega),
      beforeDigit_other m _ (by omega)]; exact hd)
    (by rwa [beforeDigit_other m _ (by decide)])
  rw [cursorDigitProgram] at hRun
  simpa [cursorEnter] using hRun

/-- Exact memory transformer for one nonempty cursor iteration. -/
def cursorTick (m : Nat → Nat) : Nat → Nat :=
  Function.update (digitMemory (beforeDigit m)) 6 (m 6 - 1)

theorem cursorTick_pointer0 (m : Nat → Nat) (ha : 9 ≤ m 0 - 1) :
    cursorTick m 0 = m 0 - 1 := by
  simp only [cursorTick, Function.update_of_ne (by decide : (0 : Nat) ≠ 6)]
  rw [digitMemory_frame _ _ (Or.inl (by decide)) (by rw [beforeDigit_zero]; omega), beforeDigit_zero]

theorem cursorTick_pointer1 (m : Nat → Nat) (ha : 9 ≤ m 0 - 1) :
    cursorTick m 1 = m 1 - 1 := by
  simp only [cursorTick, Function.update_of_ne (by decide : (1 : Nat) ≠ 6)]
  rw [digitMemory_frame _ _ (Or.inl (by decide)) (by rw [beforeDigit_zero]; omega), beforeDigit_one]

@[simp] theorem cursorTick_count (m : Nat → Nat) :
    cursorTick m 6 = m 6 - 1 := by simp [cursorTick]

theorem cursorTick_frame (m : Nat → Nat) (i : Nat) (hi : 7 ≤ i) (hne : i ≠ m 0 - 1) :
    cursorTick m i = m i := by
  have h6 : i ≠ 6 := by omega
  simp only [cursorTick, Function.update_of_ne h6]
  rw [digitMemory_frame _ _ (Or.inr (by omega)) (by rwa [beforeDigit_zero]),
    beforeDigit_other _ _ (by omega)]

theorem cursorTick_digit (m : Nat → Nat) (ha : 9 ≤ m 0 - 1) (hr : 9 ≤ m 1 - 1) :
    cursorTick m (m 0 - 1) = (m (m 0 - 1) + m 2) % m (m 1 - 1) := by
  have h6 : m 0 - 1 ≠ 6 := by omega
  simp only [cursorTick, Function.update_of_ne h6]
  conv_lhs => arg 2; rw [← beforeDigit_zero m]
  rw [digitMemory_digit, beforeDigit_zero, beforeDigit_one, beforeDigit_other m _ (by omega),
    beforeDigit_other m _ (by decide), beforeDigit_other m _ (by omega)]

theorem cursorTick_carry (m : Nat → Nat) (ha : 9 ≤ m 0 - 1) (hr : 9 ≤ m 1 - 1) :
    cursorTick m 2 = (m (m 0 - 1) + m 2) / m (m 1 - 1) := by
  simp only [cursorTick, Function.update_of_ne (by decide : (2 : Nat) ≠ 6)]
  rw [digitMemory_carry _ (by rw [beforeDigit_zero]; omega), beforeDigit_zero, beforeDigit_one,
    beforeDigit_other m _ (by omega), beforeDigit_other m _ (by decide),
    beforeDigit_other m _ (by omega)]

theorem cursor_tick_run (head tail : List Instr) (m : Nat → Nat)
    (hn : m 6 ≠ 0) (hOne : m 7 = 1) (hZero : m 8 = 0)
    (ha : 9 ≤ m 0 - 1) (hr : 9 ≤ m 1 - 1)
    (hd : m (m 0 - 1) < m (m 1 - 1)) (hc : m 2 ≤ 1) :
    run (cursorProgram head tail) ⟨head.length, m⟩ 13 =
      ⟨head.length, cursorTick m⟩ := by
  have frame (i : Nat) (hi : 6 ≤ i) (hi' : i < 9) :
      digitMemory (beforeDigit m) i = m i := by
    rw [digitMemory_frame _ _ (Or.inr hi) (by rw [beforeDigit_zero]; omega),
      beforeDigit_other _ _ (by omega)]
  rw [show 13 = 3 + (8 + 2) by decide, run_add, cursorEnter_run head tail m hn hOne,
    run_add, cursor_advance_digit head tail m ha hr hd hc,
    cursorBack_run _ _ _ (by rwa [frame 7 (by decide) (by decide)])
      (by rwa [frame 8 (by decide) (by decide)]),
    frame 6 (by decide) (by decide)]
  rfl

/-- After the coordinates have been processed, the final guard goes directly to
the supplied suffix in one step. -/
theorem cursor_exit_run (head tail : List Instr) (m : Nat → Nat) (hDone : m 6 = 0) :
    run (cursorProgram head tail) ⟨head.length, m⟩ 1 = ⟨head.length + 16, m⟩ := by
  have h0 := cursorFetch head tail 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp [run, step, h0, cursorBlock, cursorEnter, hDone]

private theorem cursor_bits_le {v M : Nat} (h : v ≤ M) : logLen v ≤ logLen M :=
  Nat.add_le_add_right (Nat.size_le_size h) 1

private theorem cursorEnter_cost (head tail : List Instr) (m : Nat → Nat) (M : Nat)
    (hn : m 6 ≠ 0) (hOne : m 7 = 1) (hcode : head.length + 16 ≤ M)
    (haM : m 0 ≤ M) (hrM : m 1 ≤ M) (hnM : m 6 ≤ M) :
    runCost (cursorProgram head tail) ⟨head.length, m⟩ 3 ≤ 3 * (1 + 6 * logLen M) := by
  have h0 := cursorFetch head tail 0 (by decide)
  simp only [Nat.add_zero] at h0
  have hminimum := cursor_bits_le (by omega : 15 ≤ M)
  have hj := cursor_bits_le hcode
  have ha := cursor_bits_le haM
  have hr := cursor_bits_le hrM
  have hn' := cursor_bits_le hnM
  have ha' := cursor_bits_le (by omega : m 0 - 1 ≤ M)
  have hr' := cursor_bits_le (by omega : m 1 - 1 ≤ M)
  simp [runCost, stepCost, step, h0, cursorFetch head tail 1 (by decide),
    cursorFetch head tail 2 (by decide), cursorBlock, cursorEnter, hn, hOne]
  norm_num [show logLen 0 = 1 by decide, show logLen 1 = 2 by decide,
    show logLen 6 = 4 by decide, show logLen 7 = 4 by decide, show logLen 15 = 5 by decide] at *
  omega

private theorem cursorBack_cost (head tail : List Instr) (m : Nat → Nat) (M : Nat)
    (hOne : m 7 = 1) (hZero : m 8 = 0) (hcode : head.length + 16 ≤ M) (hnM : m 6 ≤ M) :
    runCost (cursorProgram head tail) ⟨head.length + 14, m⟩ 2 ≤
      2 * (1 + 6 * logLen M) := by
  have hminimum := cursor_bits_le (by omega : 15 ≤ M)
  have hj := cursor_bits_le (by omega : head.length ≤ M)
  have hn := cursor_bits_le hnM
  have hn' := cursor_bits_le (by omega : m 6 - 1 ≤ M)
  simp [runCost, stepCost, step, cursorFetch head tail 14 (by decide),
    cursorFetch head tail 15 (by decide), cursorBlock, cursorEnter, digitBlock, cursorBack,
    hOne, hZero]
  norm_num [show logLen 0 = 1 by decide, show logLen 1 = 2 by decide,
    show logLen 6 = 4 by decide, show logLen 7 = 4 by decide, show logLen 8 = 5 by decide,
    show logLen 15 = 5 by decide] at *
  omega

theorem cursor_tick_cost (head tail : List Instr) (m : Nat → Nat) (M : Nat)
    (hn : m 6 ≠ 0) (hOne : m 7 = 1) (hZero : m 8 = 0)
    (ha : 9 ≤ m 0 - 1) (hr : 9 ≤ m 1 - 1)
    (hd : m (m 0 - 1) < m (m 1 - 1)) (hc : m 2 ≤ 1)
    (hcode : head.length + 16 ≤ M) (haM : m 0 ≤ M) (hrM : m 1 ≤ M) (hnM : m 6 ≤ M)
    (hradix : m (m 1 - 1) ≤ M) :
    runCost (cursorProgram head tail) ⟨head.length, m⟩ 13 ≤ 13 * (1 + 6 * logLen M) := by
  have frame (i : Nat) (hi : 6 ≤ i) (hi' : i < 9) :
      digitMemory (beforeDigit m) i = m i := by
    rw [digitMemory_frame _ _ (Or.inr hi) (by rw [beforeDigit_zero]; omega),
      beforeDigit_other _ _ (by omega)]
  have hDigit := digit_cost (head ++ cursorEnter head.length) (cursorBack head.length ++ tail)
    (beforeDigit m) M (by rw [beforeDigit_zero]; omega) (by rw [beforeDigit_one]; omega)
    (by rw [beforeDigit_zero, beforeDigit_one, beforeDigit_other m _ (by omega),
      beforeDigit_other m _ (by omega)]; exact hd)
    (by rwa [beforeDigit_other m _ (by decide)])
    (by simp [cursorEnter]; omega)
    (by rw [beforeDigit_zero]; omega) (by rw [beforeDigit_one]; omega)
    (by rw [beforeDigit_one, beforeDigit_other m _ (by omega)]; exact hradix)
  rw [cursorDigitProgram] at hDigit
  simp only [List.length_append] at hDigit
  change runCost (cursorProgram head tail) ⟨head.length + 3, beforeDigit m⟩ 8 ≤ _ at hDigit
  have hStart := cursorEnter_cost head tail m M hn hOne hcode haM hrM hnM
  have hBack := cursorBack_cost head tail (digitMemory (beforeDigit m)) M
    (by rwa [frame 7 (by decide) (by decide)]) (by rwa [frame 8 (by decide) (by decide)])
    hcode (by rwa [frame 6 (by decide) (by decide)])
  rw [show 13 = 3 + (8 + 2) by decide, runCost_add, cursorEnter_run head tail m hn hOne,
    runCost_add, cursor_advance_digit head tail m ha hr hd hc]
  omega

theorem cursor_exit_cost (head tail : List Instr) (m : Nat → Nat) (M : Nat)
    (hDone : m 6 = 0) (hcode : head.length + 16 ≤ M) :
    runCost (cursorProgram head tail) ⟨head.length, m⟩ 1 ≤ 1 + 6 * logLen M := by
  have h0 := cursorFetch head tail 0 (by decide)
  simp only [Nat.add_zero] at h0
  have hminimum := cursor_bits_le (by omega : 15 ≤ M)
  have hj := cursor_bits_le hcode
  simp [runCost, stepCost, h0, cursorBlock, cursorEnter, hDone]
  norm_num [show logLen 0 = 1 by decide, show logLen 6 = 4 by decide,
    show logLen 15 = 5 by decide] at *
  omega

#print axioms cursor_tick_run
#print axioms cursor_tick_cost
#print axioms cursor_exit_run
#print axioms cursor_exit_cost

end CountingLinExt33.RAMMixedCursor

end

section -- RAMMixedCursorStateIndex


/-!
# Mixed-radix addresses for the deadline dynamic program

The state bound in §3.4, equation (6), of the source manuscript uses one lower-core
membership mask, one infinity count, and one coordinate per finite deadline. The
chosen coordinate order is part of the input representation. A finite deadline stores
`some q` while its core element is unplaced and `none` once that element is placed.
The address equivalence covers all digit combinations. Ideal and release constraints
of the dynamic program can restrict which combinations are visited.
-/

namespace CountingLinExt33.StateIndex

/-- A sequence whose digit at each position is bounded by that position's radix. -/
def Digits : List Nat → Type
  | [] => Unit
  | radix :: radices => Fin radix × Digits radices

/-- Row-major packing. Each leading digit counts full blocks of the remaining digits. -/
def digitsEquiv : (radices : List Nat) → Digits radices ≃ Fin radices.prod
  | [] => finOneEquiv.symm
  | radix :: radices =>
      ((Equiv.refl (Fin radix)).prodCongr (digitsEquiv radices)).trans finProdFinEquiv

@[simp] theorem digitsEquiv_cons_val (radix : Nat) (radices : List Nat)
    (x : Digits (radix :: radices)) :
    (digitsEquiv (radix :: radices) x).val =
      (digitsEquiv radices x.2).val + radices.prod * x.1.val := rfl

/-- A placed deadline uses its last digit. An unplaced one stores the count itself. -/
def deadlineDigitEquiv (m : Nat) : Option (Fin (m + 1)) ≃ Fin (m + 2) :=
  finSuccEquivLast.symm

@[simp] theorem deadlineDigitEquiv_some_val (m : Nat) (q : Fin (m + 1)) :
    (deadlineDigitEquiv m (some q)).val = q.val := by
  simp [deadlineDigitEquiv]

@[simp] theorem deadlineDigitEquiv_none_val (m : Nat) :
    (deadlineDigitEquiv m none).val = m + 1 := by
  simp [deadlineDigitEquiv]

/-- States of the finite deadline coordinates, in the chosen order. -/
def DeadlineDigits : List Nat → Type
  | [] => Unit
  | m :: bounds => Option (Fin (m + 1)) × DeadlineDigits bounds

def deadlineDigitsEquiv : (bounds : List Nat) →
    DeadlineDigits bounds ≃ Digits (bounds.map fun m => m + 2)
  | [] => Equiv.refl Unit
  | m :: bounds => (deadlineDigitEquiv m).prodCongr (deadlineDigitsEquiv bounds)

/-- The lower-core mask, infinity count, and finite deadline coordinates of a DP state. -/
def State (lowerCount mInf : Nat) (bounds : List Nat) : Type :=
  Fin (2 ^ lowerCount) × Fin (mInf + 1) × DeadlineDigits bounds

def stateRadices (lowerCount mInf : Nat) (bounds : List Nat) : List Nat :=
  2 ^ lowerCount :: (mInf + 1) :: bounds.map (fun m => m + 2)

/-- The number of cells needed for one dense table of states. -/
def capacity (lowerCount mInf : Nat) (bounds : List Nat) : Nat :=
  (stateRadices lowerCount mInf bounds).prod

@[simp] theorem capacity_eq (lowerCount mInf : Nat) (bounds : List Nat) :
    capacity lowerCount mInf bounds =
      2 ^ lowerCount * (mInf + 1) * (bounds.map fun m => m + 2).prod := by
  exact (Nat.mul_assoc _ _ _).symm

/-- Rank into the table and unrank into the original compressed state. -/
def stateEquiv (lowerCount mInf : Nat) (bounds : List Nat) :
    State lowerCount mInf bounds ≃ Fin (capacity lowerCount mInf bounds) :=
  let asDigits : State lowerCount mInf bounds ≃ Digits (stateRadices lowerCount mInf bounds) :=
    (Equiv.refl (Fin (2 ^ lowerCount))).prodCongr
      ((Equiv.refl (Fin (mInf + 1))).prodCongr (deadlineDigitsEquiv bounds))
  asDigits.trans (digitsEquiv (stateRadices lowerCount mInf bounds))

/-- A zero-based address into the table for a fixed pattern. -/
def address {lowerCount mInf : Nat} {bounds : List Nat}
    (st : State lowerCount mInf bounds) : Nat :=
  (stateEquiv lowerCount mInf bounds st).val

theorem address_lt {lowerCount mInf : Nat} {bounds : List Nat}
    (st : State lowerCount mInf bounds) :
    address st < 2 ^ lowerCount * (mInf + 1) * (bounds.map fun m => m + 2).prod := by
  rw [← capacity_eq]
  exact (stateEquiv lowerCount mInf bounds st).isLt

theorem address_injective (lowerCount mInf : Nat) (bounds : List Nat) :
    Function.Injective (@address lowerCount mInf bounds) := by
  intro left right h
  exact (stateEquiv lowerCount mInf bounds).injective (Fin.ext h)

end CountingLinExt33.StateIndex

#print axioms CountingLinExt33.StateIndex.stateEquiv
#print axioms CountingLinExt33.StateIndex.address_lt
#print axioms CountingLinExt33.StateIndex.address_injective

end

section -- RAMMixedCursorRank


namespace CountingLinExt33.RAMMixedCursor

open CountingLinExt33.StateIndex

/-- Increment the rightmost coordinate first, passing each quotient leftward. -/
def bump : (radices : List Nat) → Digits radices → Nat → Digits radices × Nat
  | [], _, carry => ((), carry)
  | r :: rs, ds, carry =>
    let suffix := bump rs ds.2 carry
    let total := ds.1.val + suffix.2
    ((⟨total % r, Nat.mod_lt _ (by have h := ds.1.isLt; omega)⟩, suffix.1), total / r)

theorem div_le_one_of_digit {x r c : Nat} (hd : x < r) (hc : c ≤ 1) :
    (x + c) / r ≤ 1 := by
  by_cases h : x + c < r
  · simp [Nat.div_eq_of_lt h]
  · have heq : x + c = r := by omega
    rw [heq, Nat.div_self (by omega)]

theorem bump_carry_le_one (radices : List Nat) (ds : Digits radices) (carry : Nat)
    (hc : carry ≤ 1) : (bump radices ds carry).2 ≤ 1 := by
  induction radices with
  | nil => exact hc
  | cons r rs ih => exact div_le_one_of_digit ds.1.isLt (ih ds.2)

theorem bump_rank_carry (radices : List Nat) (ds : Digits radices) (carry : Nat) :
    (digitsEquiv radices (bump radices ds carry).1).val +
      radices.prod * (bump radices ds carry).2 =
      (digitsEquiv radices ds).val + carry := by
  induction radices with
  | nil => simp [bump, digitsEquiv, finOneEquiv]
  | cons r rs ih =>
    let suffix := bump rs ds.2 carry
    let total := ds.1.val + suffix.2
    rw [digitsEquiv_cons_val, digitsEquiv_cons_val, List.prod_cons]
    change (digitsEquiv rs suffix.1).val + rs.prod * (total % r) +
        (r * rs.prod) * (total / r) =
      (digitsEquiv rs ds.2).val + rs.prod * ds.1.val + carry
    have hs : (digitsEquiv rs suffix.1).val + rs.prod * suffix.2 =
        (digitsEquiv rs ds.2).val + carry := ih ds.2
    calc
      _ = (digitsEquiv rs suffix.1).val + rs.prod * (total % r + r * (total / r)) := by ring
      _ = (digitsEquiv rs suffix.1).val + rs.prod * total := by rw [Nat.mod_add_div]
      _ = ((digitsEquiv rs suffix.1).val + rs.prod * suffix.2) + rs.prod * ds.1.val := by
          dsimp [total]
          ring
      _ = _ := by rw [hs]; omega

/-- The mixed-radix successor is addition modulo the exact row-major capacity. -/
theorem bump_rank_mod (radices : List Nat) (ds : Digits radices) (carry : Nat) :
    (digitsEquiv radices (bump radices ds carry).1).val =
      ((digitsEquiv radices ds).val + carry) % radices.prod := by
  rw [← bump_rank_carry]
  nth_rewrite 1 [Nat.add_mod]
  simp [Nat.mul_mod, Nat.mod_eq_of_lt (digitsEquiv radices (bump radices ds carry).1).isLt]

/-- Repeatedly apply one wraparound increment. -/
def advance (radices : List Nat) (ds : Digits radices) : Nat → Digits radices
  | 0 => ds
  | k + 1 => (bump radices (advance radices ds k) 1).1

theorem advance_rank (radices : List Nat) (ds : Digits radices) (k : Nat) :
    (digitsEquiv radices (advance radices ds k)).val =
      ((digitsEquiv radices ds).val + k) % radices.prod := by
  induction k with
  | zero => simp [advance, Nat.mod_eq_of_lt (digitsEquiv radices ds).isLt]
  | succ k ih =>
    rw [advance, bump_rank_mod, ih, ← Nat.add_assoc]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
    conv_rhs => rw [Nat.add_mod]

#print axioms bump_rank_carry
#print axioms bump_rank_mod
#print axioms advance_rank

end CountingLinExt33.RAMMixedCursor

end

section -- RAMMixedCursorScan


namespace CountingLinExt33.RAMMixedCursor

open MinrankTW CountingLinExt33.RAMFootprint CountingLinExt33.StateIndex

/-- The digit and radix arrays store their most significant coordinate first. -/
def Stores (m : Nat → Nat) (a b : Nat) :
    (radices : List Nat) → Digits radices → Prop
  | [], _ => True
  | r :: rs, ds => m a = ds.1.val ∧ m b = r ∧ Stores m (a + 1) (b + 1) rs ds.2

private theorem stores_congr (m n : Nat → Nat) (a b : Nat)
    (rs : List Nat) (ds : Digits rs)
    (hd : ∀ i < rs.length, n (a + i) = m (a + i))
    (hr : ∀ i < rs.length, n (b + i) = m (b + i)) :
    Stores n a b rs ds ↔ Stores m a b rs ds := by
  induction rs generalizing a b with
  | nil => rfl
  | cons r rs ih =>
    have ha : n a = m a := by simpa using hd 0 (by simp)
    have hb : n b = m b := by simpa using hr 0 (by simp)
    simp only [Stores, ha, hb]
    rw [ih (a + 1) (b + 1) ds.2]
    · intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hd (i + 1) (by simpa)
    · intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hr (i + 1) (by simpa)

structure ScanEffect (initial : Nat → Nat) (entry limit digitsStart radicesStart remaining : Nat)
    (radices : List Nat) (ds : Digits radices) (c : Config) (cost : Nat) : Prop where
  pc : c.pc = entry
  stores : Stores c.mem digitsStart radicesStart radices (bump radices ds (initial 2)).1
  digitsPointer : c.mem 0 = digitsStart
  radicesPointer : c.mem 1 = radicesStart
  carry : c.mem 2 = (bump radices ds (initial 2)).2
  count : c.mem 6 = remaining
  frame : ∀ i, 7 ≤ i → (i < digitsStart ∨ digitsStart + radices.length ≤ i) → c.mem i = initial i
  cost_le : cost ≤ 13 * radices.length * (1 + 6 * logLen limit)

private theorem config_at (c : Config) (entry : Nat) (h : c.pc = entry) :
    c = ⟨entry, c.mem⟩ := by
  cases c
  cases h
  rfl

set_option maxHeartbeats 2000000 in
/-- Run an exact number of iterations of the uniform cursor. An additional
unprocessed prefix can remain, counted by `remaining`. -/
theorem cursor_scan (head tail : List Instr) (m : Nat → Nat)
    (M a b remaining : Nat) (radices : List Nat) (ds : Digits radices)
    (hs : Stores m a b radices ds)
    (hDigit : m 0 = a + radices.length) (hRadix : m 1 = b + radices.length)
    (hCount : m 6 = remaining + radices.length)
    (hOne : m 7 = 1) (hZero : m 8 = 0) (hCarry : m 2 ≤ 1)
    (ha : 9 ≤ a) (hb : 9 ≤ b)
    (hsep : a + radices.length ≤ b ∨ b + radices.length ≤ a)
    (hCode : head.length + 16 ≤ M)
    (hDigitM : m 0 ≤ M) (hRadixM : m 1 ≤ M) (hCountM : m 6 ≤ M)
    (hRadicesM : ∀ r ∈ radices, r ≤ M) :
    ScanEffect m head.length M a b remaining radices ds
      (run (cursorProgram head tail) ⟨head.length, m⟩ (13 * radices.length))
      (runCost (cursorProgram head tail) ⟨head.length, m⟩ (13 * radices.length)) := by
  induction radices generalizing m a b remaining with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, run, runCost]
    exact ⟨rfl, trivial, by simpa using hDigit, by simpa using hRadix, rfl,
      by simpa using hCount, fun _ _ _ => rfl, Nat.zero_le _⟩
  | cons r rs ih =>
    change m a = ds.1.val ∧ m b = r ∧ Stores m (a + 1) (b + 1) rs ds.2 at hs
    have hn : (r :: rs).length = rs.length + 1 := rfl
    have hS := ih m (a + 1) (b + 1) (remaining + 1) ds.2 hs.2.2
      (by omega) (by omega) (by omega) hOne hZero hCarry
      (by omega) (by omega) (by omega) hDigitM hRadixM hCountM
      (fun x hx => hRadicesM x (List.mem_cons_of_mem _ hx))
    let n := (run (cursorProgram head tail) ⟨head.length, m⟩ (13 * rs.length)).mem
    have hConfig :
        run (cursorProgram head tail) ⟨head.length, m⟩ (13 * rs.length) =
          ⟨head.length, n⟩ := config_at _ _ hS.pc
    have h0 : n 0 - 1 = a := by have := hS.digitsPointer; change n 0 = a + 1 at this; omega
    have h1 : n 1 - 1 = b := by have := hS.radicesPointer; change n 1 = b + 1 at this; omega
    have h6 : n 6 = remaining + 1 := hS.count
    have h7 : n 7 = 1 :=
      (hS.frame 7 (by decide) (Or.inl (by omega))).trans hOne
    have h8 : n 8 = 0 :=
      (hS.frame 8 (by decide) (Or.inl (by omega))).trans hZero
    have h2 : n 2 = (bump rs ds.2 (m 2)).2 := hS.carry
    have hc : n 2 ≤ 1 := by rw [h2]; exact bump_carry_le_one _ _ _ hCarry
    have haRead : n a = ds.1.val :=
      (hS.frame a (by omega) (Or.inl (by omega))).trans hs.1
    have hbOutside : b < a + 1 ∨ a + 1 + rs.length ≤ b := by omega
    have hbRead : n b = r :=
      (hS.frame b (by omega) hbOutside).trans hs.2.1
    have hLess : n (n 0 - 1) < n (n 1 - 1) := by
      rw [h0, h1, haRead, hbRead]
      exact ds.1.isLt
    have hBound : n (n 1 - 1) ≤ M := by rw [h1, hbRead]; exact hRadicesM r (by simp)
    have hA : 9 ≤ n 0 - 1 := by omega
    have hB : 9 ≤ n 1 - 1 := by omega
    have hStep := cursor_tick_run head tail n (by omega) h7 h8 hA hB hLess hc
    have hCost := cursor_tick_cost head tail n M (by omega) h7 h8 hA hB hLess hc hCode
      (by have := hS.digitsPointer; change n 0 = a + 1 at this; omega)
      (by have := hS.radicesPointer; change n 1 = b + 1 at this; omega)
      (by omega) hBound
    have dFrame (i : Nat) (hi : 7 ≤ i) (hne : i ≠ a) : cursorTick n i = n i :=
      cursorTick_frame n i hi (by rwa [h0])
    have hRadixNe : ∀ i < rs.length + 1, b + i ≠ a := by
      intro i hi
      omega
    have hStores' : Stores (cursorTick n) a b (r :: rs) (bump (r :: rs) ds (m 2)).1 := by
      simp only [bump, Stores]
      refine ⟨?_, (dFrame b (by omega) (by simpa using hRadixNe 0 (by omega))).trans hbRead, ?_⟩
      · rw [← h0, cursorTick_digit n hA hB, h0, h1, haRead, hbRead, h2]
      · apply (stores_congr n (cursorTick n) (a + 1) (b + 1) rs _ ?_ ?_).2 hS.stores
        · intro i hi
          exact dFrame _ (by omega) (by omega)
        · intro i hi
          exact dFrame _ (by omega) (by
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using hRadixNe (i + 1) (by omega))
    have hCarry' : cursorTick n 2 = (bump (r :: rs) ds (m 2)).2 := by
      rw [cursorTick_carry n hA hB, h0, h1, haRead, hbRead, h2]
      rfl
    have hTimes : 13 * (r :: rs).length = 13 * rs.length + 13 := by omega
    rw [hTimes, run_add, runCost_add, hConfig, hStep]
    refine ⟨rfl, hStores', (cursorTick_pointer0 n hA).trans h0,
      (cursorTick_pointer1 n hA).trans h1, hCarry', by simp [h6], ?_, ?_⟩
    · intro i hi hf
      exact (dFrame i hi (by omega)).trans (hS.frame i hi (by omega))
    · rw [hTimes, Nat.add_mul]
      exact Nat.add_le_add hS.cost_le hCost

/-- Complete successor block, with exactly `13 * radices.length + 1` steps.
It preserves every address at least 7 outside the digit array, including the
radix array because the two regions are disjoint. -/
theorem cursor_successor (head tail : List Instr) (m : Nat → Nat)
    (M a b : Nat) (radices : List Nat) (ds : Digits radices)
    (hs : Stores m a b radices ds)
    (hDigit : m 0 = a + radices.length) (hRadix : m 1 = b + radices.length)
    (hCount : m 6 = radices.length) (hOne : m 7 = 1) (hZero : m 8 = 0) (hCarry : m 2 = 1)
    (ha : 9 ≤ a) (hb : 9 ≤ b)
    (hsep : a + radices.length ≤ b ∨ b + radices.length ≤ a)
    (hCode : head.length + 16 ≤ M)
    (hDigitM : m 0 ≤ M) (hRadixM : m 1 ≤ M) (hCountM : m 6 ≤ M)
    (hRadicesM : ∀ r ∈ radices, r ≤ M) :
    let t := 13 * radices.length + 1
    let c := run (cursorProgram head tail) ⟨head.length, m⟩ t
    ∃ ds' : Digits radices,
      c.pc = head.length + 16 ∧ Stores c.mem a b radices ds' ∧
      (digitsEquiv radices ds').val = ((digitsEquiv radices ds).val + 1) % radices.prod ∧
      (digitsEquiv radices ds').val + radices.prod * c.mem 2 = (digitsEquiv radices ds).val + 1 ∧
      c.mem 0 = a ∧ c.mem 1 = b ∧ c.mem 6 = 0 ∧
      (∀ i, 7 ≤ i → (i < a ∨ a + radices.length ≤ i) → c.mem i = m i) ∧
      runCost (cursorProgram head tail) ⟨head.length, m⟩ t ≤ t * (1 + 6 * logLen M) := by
  have hScan := cursor_scan head tail m M a b 0 radices ds hs hDigit hRadix
    (by simpa using hCount) hOne hZero (by simp [hCarry]) ha hb hsep hCode
    hDigitM hRadixM hCountM hRadicesM
  dsimp only
  let n := (run (cursorProgram head tail) ⟨head.length, m⟩ (13 * radices.length)).mem
  have hRun : run (cursorProgram head tail) ⟨head.length, m⟩ (13 * radices.length) =
      ⟨head.length, n⟩ := config_at _ _ hScan.pc
  have hDone : n 6 = 0 := hScan.count
  rw [run_add, runCost_add, hRun, cursor_exit_run head tail n hDone]
  refine ⟨(bump radices ds 1).1, rfl, ?_, bump_rank_mod radices ds 1, ?_,
    hScan.digitsPointer, hScan.radicesPointer, hScan.count, hScan.frame, ?_⟩
  · have h := hScan.stores
    rwa [hCarry] at h
  · have hc : n 2 = (bump radices ds 1).2 := hScan.carry.trans (by rw [hCarry])
    change _ + radices.prod * n 2 = _
    rw [hc]
    exact bump_rank_carry radices ds 1
  · simpa [Nat.add_mul] using Nat.add_le_add hScan.cost_le (cursor_exit_cost head tail n M hDone hCode)

#print axioms cursor_scan
#print axioms cursor_successor

end CountingLinExt33.RAMMixedCursor

end

section -- RAMMixedCursorPublication


namespace CLEDPAudit

open MinrankTW CountingLinExt33.RAMMixedCursor CountingLinExt33.StateIndex

private theorem shift (a i : Nat) : a + i.succ = a + 1 + i := by omega

private theorem shifted (memory : Nat → Nat) (a : Nat) :
    (fun i => memory (a + i)) ∘ Nat.succ = fun i => memory (a + 1 + i) := by
  funext i
  change memory (a + i.succ) = memory (a + 1 + i)
  rw [shift a i]

private theorem stores_from_memory (memory : Nat → Nat) (size a b : Nat)
    (valid : ∀ i < size, memory (a + i) < memory (b + i)) :
    ∃ digits : Digits ((List.range size).map (fun i => memory (b + i))),
      Stores memory a b _ digits := by
  induction size generalizing a b with
  | zero => exact ⟨(), trivial⟩
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [shifted memory b]
    simp only [Nat.add_zero]
    obtain ⟨tail, hTail⟩ := ih (a + 1) (b + 1) (by
      intro i hi
      have hi' := valid i.succ (by omega)
      rwa [shift a i, shift b i] at hi')
    refine ⟨(⟨memory a, ?_⟩, tail), rfl, rfl, hTail⟩
    simpa using valid 0 (by omega)

private theorem valid_from_stores (memory : Nat → Nat) (a b : Nat)
    (rs : List Nat) (ds : Digits rs) (h : Stores memory a b rs ds) :
    ∀ i < rs.length, memory (a + i) < memory (b + i) := by
  induction rs generalizing a b with
  | nil => simp
  | cons r rs ih =>
    change memory a = ds.1.val ∧ memory b = r ∧ Stores memory (a + 1) (b + 1) rs ds.2 at h
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero, h.1, h.2.1] using ds.1.isLt
    | succ i =>
      rw [shift a i, shift b i]
      exact ih _ _ _ h.2.2 i (by simpa using hi)

private theorem fold_rank (memory : Nat → Nat) (a b : Nat)
    (rs : List Nat) (ds : Digits rs) (h : Stores memory a b rs ds) (acc : Nat) :
    (List.range rs.length).foldl (fun k i => k * memory (b + i) + memory (a + i)) acc =
      acc * rs.prod + (digitsEquiv rs ds).val := by
  induction rs generalizing a b acc with
  | nil => simp [digitsEquiv, finOneEquiv]
  | cons r rs ih =>
    change memory a = ds.1.val ∧ memory b = r ∧ Stores memory (a + 1) (b + 1) rs ds.2 at h
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have foldShift :
        (fun k i => k * memory (b + i.succ) + memory (a + i.succ)) =
          (fun k i => k * memory (b + 1 + i) + memory (a + 1 + i)) := by
      funext k i
      rw [shift a i, shift b i]
    simp only [Nat.add_zero, h.1, h.2.1, foldShift, List.prod_cons]
    rw [ih _ _ _ h.2.2]
    change (acc * r + ds.1.val) * rs.prod + (digitsEquiv rs ds.2).val =
      acc * (r * rs.prod) + ((digitsEquiv rs ds.2).val + rs.prod * ds.1.val)
    ring

/-- One uniform relocatable RAM block computes the row-major successor of
disjoint mixed-radix arrays, including wraparound, with logarithmic cost. -/
theorem mixed_radix_cursor_body :
    ∃ block : Nat → List MinrankTW.Instr,
      (∀ entry, (block entry).length = 16) ∧
      ∀ (head suffix : List MinrankTW.Instr) (memory : Nat → Nat)
        (size digitBase radixBase ceiling : Nat),
        memory 0 = digitBase + size → memory 1 = radixBase + size →
        memory 2 = 1 → memory 6 = size → memory 7 = 1 → memory 8 = 0 →
        9 ≤ digitBase → 9 ≤ radixBase →
        (digitBase + size ≤ radixBase ∨ radixBase + size ≤ digitBase) →
        head.length + 16 ≤ ceiling →
        digitBase + size ≤ ceiling → radixBase + size ≤ ceiling →
        (∀ i < size, memory (digitBase + i) < memory (radixBase + i) ∧
          memory (radixBase + i) ≤ ceiling) →
        let code := (head ++ block head.length) ++ suffix
        let steps := 13 * size + 1
        let finish := MinrankTW.run code ⟨head.length, memory⟩ steps
        let capacity := ((List.range size).map (fun i => memory (radixBase + i))).prod
        let rank := fun (m : Nat → Nat) =>
          (List.range size).foldl (fun k i => k * m (radixBase + i) + m (digitBase + i)) 0
        finish.pc = head.length + 16 ∧
          (∀ i < size, finish.mem (digitBase + i) < finish.mem (radixBase + i)) ∧
          rank finish.mem = (rank memory + 1) % capacity ∧
          rank finish.mem + capacity * finish.mem 2 = rank memory + 1 ∧
          finish.mem 0 = digitBase ∧ finish.mem 1 = radixBase ∧ finish.mem 6 = 0 ∧
          (∀ addr, 7 ≤ addr → (addr < digitBase ∨ digitBase + size ≤ addr) →
            finish.mem addr = memory addr) ∧
          MinrankTW.runCost code ⟨head.length, memory⟩ steps ≤
            steps * (1 + 6 * MinrankTW.logLen ceiling) := by
  refine ⟨cursorBlock, fun _ => rfl, ?_⟩
  intro head suffix memory size a b ceiling hDigit hRadix hCarry hCount hOne hZero
    ha hb hSep hCode hDigitM hRadixM hValid
  let radices := (List.range size).map (fun i => memory (b + i))
  have hLen : radices.length = size := by simp [radices]
  obtain ⟨ds, hStores⟩ := stores_from_memory memory size a b (fun i hi => (hValid i hi).1)
  have hWords : ∀ r ∈ radices, r ≤ ceiling := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact (hValid i (List.mem_range.mp hi)).2
  have h := cursor_successor head suffix memory ceiling a b radices ds hStores
    (by simpa [hLen] using hDigit) (by simpa [hLen] using hRadix)
    (by simpa [hLen] using hCount) hOne hZero hCarry ha hb (by simpa [hLen]) hCode
    (by rwa [hDigit]) (by rwa [hRadix]) (by omega) hWords
  dsimp only at h ⊢
  rw [hLen] at h
  obtain ⟨ds', hPc, hStores', hRank, hRankCarry, h0, h1, h6, hFrame, hCost⟩ := h
  have hBefore := fold_rank memory a b radices ds hStores 0
  have hAfter := fold_rank _ a b radices ds' hStores' 0
  simp only [hLen, Nat.zero_mul, Nat.zero_add, cursorProgram] at hBefore hAfter
  have hValid' := valid_from_stores _ a b radices ds' hStores'
  refine ⟨hPc, by simpa only [hLen, cursorProgram] using hValid', ?_, ?_, h0, h1, h6, hFrame, hCost⟩
  · rw [hBefore, hAfter]
    exact hRank
  · rw [hBefore, hAfter]
    exact hRankCarry

end CLEDPAudit

#print axioms CLEDPAudit.mixed_radix_cursor_body

end

namespace CLEDPAudit

theorem _root_.solution :
    ∃ block : Nat → List MinrankTW.Instr,
      (∀ entry, (block entry).length = 16) ∧
      ∀ (head suffix : List MinrankTW.Instr) (memory : Nat → Nat)
        (size digitBase radixBase ceiling : Nat),
        memory 0 = digitBase + size → memory 1 = radixBase + size →
        memory 2 = 1 → memory 6 = size → memory 7 = 1 → memory 8 = 0 →
        9 ≤ digitBase → 9 ≤ radixBase →
        (digitBase + size ≤ radixBase ∨ radixBase + size ≤ digitBase) →
        head.length + 16 ≤ ceiling →
        digitBase + size ≤ ceiling → radixBase + size ≤ ceiling →
        (∀ i < size, memory (digitBase + i) < memory (radixBase + i) ∧
          memory (radixBase + i) ≤ ceiling) →
        let code := (head ++ block head.length) ++ suffix
        let steps := 13 * size + 1
        let finish := MinrankTW.run code ⟨head.length, memory⟩ steps
        let capacity := ((List.range size).map (fun i => memory (radixBase + i))).prod
        let rank := fun (m : Nat → Nat) =>
          (List.range size).foldl (fun k i => k * m (radixBase + i) + m (digitBase + i)) 0
        finish.pc = head.length + 16 ∧
          (∀ i < size, finish.mem (digitBase + i) < finish.mem (radixBase + i)) ∧
          rank finish.mem = (rank memory + 1) % capacity ∧
          rank finish.mem + capacity * finish.mem 2 = rank memory + 1 ∧
          finish.mem 0 = digitBase ∧ finish.mem 1 = radixBase ∧ finish.mem 6 = 0 ∧
          (∀ addr, 7 ≤ addr → (addr < digitBase ∨ digitBase + size ≤ addr) →
            finish.mem addr = memory addr) ∧
          MinrankTW.runCost code ⟨head.length, memory⟩ steps ≤
            steps * (1 + 6 * MinrankTW.logLen ceiling) := CLEDPAudit.mixed_radix_cursor_body

end CLEDPAudit
