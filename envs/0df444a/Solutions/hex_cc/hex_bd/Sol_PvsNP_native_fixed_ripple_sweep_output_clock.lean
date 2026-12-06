-- Prove2me | solution 1 for PvsNP.native_fixed_ripple_sweep_output_clock
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:25:07.922786+00:00
-- url     : https://prove2.me/submissions/21ca6915-a6c4-4ef9-90fb-0d8c22056aa4

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

namespace PvsNP.NativeSweepVisitEffects

open Function Turing.MultiTapeTM.Universal

def ripple : Bool → List Bool → List Bool × Bool
  | carry, [] => ([], carry)
  | carry, bit :: tail =>
    let r := ripple (carry && bit) tail
    ((xor bit carry) :: r.1, r.2)

def value : List Bool → ℕ
  | [] => 0
  | bit :: tail => bit.toNat + 2 * value tail

theorem ripple_length (carry : Bool) (word : List Bool) :
    (ripple carry word).1.length = word.length := by
  induction word generalizing carry with
  | nil => rfl
  | cons bit tail ih => simp [ripple, ih]

theorem value_lt_pow (word : List Bool) : value word < 2 ^ word.length := by
  induction word with
  | nil => decide
  | cons bit tail ih =>
    cases bit <;> simp only [value, Bool.toNat_false, Bool.toNat_true, List.length_cons,
      pow_succ] <;> omega

theorem ripple_value (carry : Bool) (word : List Bool) :
    value (ripple carry word).1 + 2 ^ word.length * (ripple carry word).2.toNat =
      value word + carry.toNat := by
  induction word generalizing carry with
  | nil => simp [ripple, value]
  | cons bit tail ih =>
    cases bit <;> cases carry
    all_goals
      have h := ih (by exact Bool.false)
      have h' := ih (by exact Bool.true)
      simp only [ripple, Bool.and_false, Bool.and_true,
        Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        value, List.length_cons, pow_succ, Bool.toNat_false, Bool.toNat_true] at *
      nlinarith

def bitCell (bit : Bool) : Option ℕ := some (if bit then 1 else 0)
def lMark : Option ℕ := some 2
def rMark : Option ℕ := some 3
def scanState (carry : Bool) : ℕ := if carry then 2 else 1
def backState (overflow : Bool) : ℕ := if overflow then 4 else 3

def row (state : ℕ) (readSymbol : Option ℕ) (writeSymbol : Option (Option ℕ))
    (movement : SignType) (next : Option ℕ) (out : Option ℕ := none) : Key × Act :=
  (⟨state, none, [readSymbol]⟩, ⟨.zero, [(writeSymbol, movement)], out, next⟩)

def loop (out : ℕ) : Desc :=
  ⟨1, 3, [
    row 3 lMark none .pos (some 2),
    row 4 lMark none .zero none (some out),
    row 1 (bitCell false) none .pos (some 1),
    row 1 (bitCell true) none .pos (some 1),
    row 2 (bitCell false) (some (bitCell true)) .pos (some 1),
    row 2 (bitCell true) (some (bitCell false)) .pos (some 2),
    row 1 rMark none .neg (some 3),
    row 2 rMark none .neg (some 4),
    row 3 (bitCell false) none .neg (some 3),
    row 3 (bitCell true) none .neg (some 3),
    row 4 (bitCell false) none .neg (some 4),
    row 4 (bitCell true) none .neg (some 4)]⟩

def config (q : ℕ) (head : ℤ) (left right : List (Option ℕ)) : SCfg :=
  ⟨some q, 0, [⟨head, left, right⟩]⟩

def behind (q : ℕ) (head : ℤ) (front rear : List (Option ℕ)) : SCfg :=
  config q head front.tail (front.headD none :: rear)

def checkpoint (overflow : Bool) (head : ℤ) (left : List (Option ℕ))
    (bits : List Bool) (right : List (Option ℕ)) : SCfg :=
  config (backState overflow) head left (lMark :: bits.map bitCell ++ rMark :: right)

private theorem start (input : List ℕ) (out : ℕ) (z : ℤ) (l r : List (Option ℕ))
    (emitted : List ℕ) :
    stepOut (loop out) input (config (backState false) z l (lMark :: r), emitted) =
      (config (scanState true) (z+1) (lMark :: l) r, emitted) := by
  simp [stepOut, step, SCfg.key, inputSymbol, config, loop, row, bitCell, lMark, rMark,
    scanState, backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

private theorem scan_bit (input : List ℕ) (out : ℕ) (c bit : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (config (scanState c) z l (bitCell bit :: r), emitted) =
      (config (scanState (c && bit)) (z+1) (bitCell (xor bit c) :: l) r, emitted) := by
  cases c <;> cases bit <;>
    simp [stepOut, step, SCfg.key, inputSymbol, config, loop, row, bitCell, lMark, rMark,
      scanState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, Tape.write,
      moveInput]

private theorem turn (input : List ℕ) (out : ℕ) (c : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (config (scanState c) z l (rMark :: r), emitted) =
      (behind (backState c) (z-1) l (rMark :: r), emitted) := by
  cases c <;>
    simp [stepOut, step, SCfg.key, inputSymbol, config, behind, loop, row, bitCell, lMark, rMark,
      scanState, backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

private theorem back_bit (input : List ℕ) (out : ℕ) (c bit : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (behind (backState c) z (bitCell bit :: l) r, emitted) =
      (behind (backState c) (z-1) l (bitCell bit :: r), emitted) := by
  cases c <;> cases bit <;>
    simp [stepOut, step, SCfg.key, inputSymbol, config, behind, loop, row, bitCell, lMark, rMark,
      backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

theorem scan (input : List ℕ) (out : ℕ) (bits : List Bool) (carry : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[bits.length]
      (config (scanState carry) z l (bits.map bitCell ++ r), emitted) =
      (config (scanState (ripple carry bits).2) (z + bits.length)
        ((ripple carry bits).1.reverse.map bitCell ++ l) r, emitted) := by
  induction bits generalizing carry z l with
  | nil => simp [ripple]
  | cons bit tail ih =>
    simp only [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    rw [scan_bit, ih]
    simp only [ripple, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, Nat.cast_succ]
    congr 2
    omega

theorem rewind (input : List ℕ) (out : ℕ) (revBits : List Bool) (carry : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[revBits.length]
      (behind (backState carry) z (revBits.map bitCell ++ l) r, emitted) =
      (behind (backState carry) (z - revBits.length) l (revBits.reverse.map bitCell ++ r),
        emitted) := by
  induction revBits generalizing z r with
  | nil => simp
  | cons bit tail ih =>
    simp only [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    rw [back_bit, ih]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, Nat.cast_succ]
    congr 2
    omega

/-- One full increment and rewind has a fixed clock and leaves the carry as the overflow flag. -/
theorem round (input : List ℕ) (out : ℕ) (z : ℤ) (left : List (Option ℕ))
    (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[2 * (bits.length + 1)]
      (checkpoint false z left bits right, emitted) =
      (checkpoint (ripple true bits).2 z left (ripple true bits).1 right, emitted) := by
  rw [show 2 * (bits.length + 1) = bits.length + (1 + (bits.length + 1)) by omega]
  simp only [iterate_add_apply, iterate_one]
  unfold checkpoint
  simp only [List.cons_append]
  rw [start, scan, turn]
  have length : (ripple true bits).1.reverse.length = bits.length := by
    rw [List.length_reverse, ripple_length]
  conv_lhs => rw [← length]
  rw [rewind]
  simp only [List.reverse_reverse, length, behind, List.tail_cons, List.headD_cons]
  congr 2
  omega

/-- The overflow dock emits its unique final output and silently halts. -/
theorem emit_after_overflow (input : List ℕ) (out : ℕ) (z : ℤ) (left : List (Option ℕ))
    (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (checkpoint true z left bits right, emitted) =
      (⟨none, 0, [⟨z, left, lMark :: bits.map bitCell ++ rMark :: right⟩]⟩, emitted ++ [out]) := by
  simp [stepOut, step, SCfg.key, inputSymbol, checkpoint, config, loop, row, bitCell, lMark, rMark,
    backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

def wordAt (k : ℕ) : ℕ → List Bool
  | 0 => List.replicate k false
  | n + 1 => (ripple true (wordAt k n)).1

theorem wordAt_length (k n : ℕ) : (wordAt k n).length = k := by
  induction n with
  | zero => simp [wordAt]
  | succ n ih => simp [wordAt, ripple_length, ih]

private theorem value_replicate_zero (k : ℕ) : value (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, value, ih]

theorem wordAt_value (k n : ℕ) (hn : n < 2 ^ k) : value (wordAt k n) = n := by
  induction n with
  | zero => simp [wordAt, value_replicate_zero]
  | succ n ih =>
    have e := ripple_value true (wordAt k n)
    rw [wordAt_length, ih (by omega)] at e
    change value (wordAt k (n+1)) + 2^k * (ripple true (wordAt k n)).2.toNat =
      n + 1 at e
    cases h : (ripple true (wordAt k n)).2 <;> rw [h] at e <;> simp only [
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at e <;> omega

theorem wordAt_carry (k n : ℕ) (hn : n < 2 ^ k) :
    (ripple true (wordAt k n)).2 = decide (n + 1 = 2 ^ k) := by
  have e := ripple_value true (wordAt k n)
  rw [wordAt_length, wordAt_value k n hn] at e
  have bound := value_lt_pow (wordAt k (n+1))
  rw [wordAt_length] at bound
  change value (wordAt k (n+1)) + 2^k * (ripple true (wordAt k n)).2.toNat = n + 1 at e
  cases h : (ripple true (wordAt k n)).2
  · rw [h] at e
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at e
    simp [show n+1 ≠ 2^k by omega]
  · rw [h] at e
    simp only [Bool.toNat_true, Nat.mul_one] at e
    simp [show n+1 = 2^k by omega]

/-- The counter reaches each round checkpoint, including the overflow checkpoint, without output. -/
theorem run_checkpoint (input : List ℕ) (out k n : ℕ) (hn : n ≤ 2^k) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[2 * (k + 1) * n]
      (checkpoint false z left (wordAt k 0) right, emitted) =
      (checkpoint (decide (n = 2^k)) z left (wordAt k n) right, emitted) := by
  induction n with
  | zero => simp [Nat.ne_of_lt (Nat.two_pow_pos k)]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih (by omega)]
    simp only [show n ≠ 2^k by omega, decide_false]
    have h := round input out z left (wordAt k n) right emitted
    rw [wordAt_length, wordAt_carry k n (by omega)] at h
    exact h

private theorem output_prefix (d : Desc) (x : List ℕ) (c : SCfg × List ℕ) (t : ℕ) :
    c.2 <+: ((stepOut d x)^[t] c).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ih.trans ⟨_, rfl⟩

private theorem halted_iterate (d : Desc) (x : List ℕ) (c : SCfg × List ℕ)
    (hc : c.1.state = none) (t : ℕ) : (stepOut d x)^[t] c = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ih]; simp [stepOut, step, hc]

/-- Relative to the supplied checkpoint, the first output appears exactly at the step after
overflow reaches the left marker. The live-state flag changes at the same clock. -/
theorem run_output_clock (input : List ℕ) (out k time : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) :
    let clock := 2 * (k + 1) * 2^k
    let c := (stepOut (loop out) input)^[time]
      (checkpoint false z left (wordAt k 0) right, emitted)
    (c.2, c.1.state.isNone) =
      if time ≤ clock then (emitted, false) else (emitted ++ [out], true) := by
  let c₀ := (checkpoint false z left (wordAt k 0) right, emitted)
  let clock := 2 * (k + 1) * 2^k
  let next := stepOut (loop out) input
  let cH := (checkpoint true z left (wordAt k (2^k)) right, emitted)
  let final : SCfg × List ℕ :=
    (⟨none, 0, [⟨z, left, lMark :: (wordAt k (2^k)).map bitCell ++ rMark :: right⟩]⟩,
      emitted ++ [out])
  have runH : next^[clock] c₀ = cH := by
    simpa [clock, c₀, next, cH] using run_checkpoint input out k (2^k) le_rfl z left right emitted
  have halt : next^[clock+1] c₀ = final := by
    rw [iterate_succ_apply', runH]
    exact emit_after_overflow input out z left (wordAt k (2^k)) right emitted
  change ((next^[time] c₀).2, (next^[time] c₀).1.state.isNone) =
    if time ≤ clock then (emitted, false) else (emitted ++ [out], true)
  split_ifs with h
  · have e : next^[clock - time] (next^[time] c₀) = cH := by
      rw [← iterate_add_apply, show clock - time + time = clock by omega, runH]
    have p₁ : emitted <+: (next^[time] c₀).2 := output_prefix (loop out) input c₀ time
    have p₂ := output_prefix (loop out) input (next^[time] c₀) (clock - time)
    change (next^[time] c₀).2 <+: (next^[clock - time] (next^[time] c₀)).2 at p₂
    rw [e] at p₂
    have hp : (next^[time] c₀).2 = emitted := by
      obtain ⟨suffix, h₂⟩ := p₂
      change (next^[time] c₀).2 ++ suffix = emitted at h₂
      have len₁ := List.IsPrefix.length_le p₁
      have len₂ := congrArg List.length h₂
      simp only [List.length_append] at len₂
      have : suffix = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [this] using h₂
    have hs : (next^[time] c₀).1.state ≠ none := by
      intro hc
      have hh := halted_iterate (loop out) input (next^[time] c₀) hc (clock - time)
      change next^[clock - time] (next^[time] c₀) = next^[time] c₀ at hh
      rw [e] at hh
      rw [← hh] at hc
      simp [cH, checkpoint, config] at hc
    rw [hp]
    cases he : (next^[time] c₀).1.state with
    | none => exact (hs he).elim
    | some q => rfl
  · have e : next^[time] c₀ = final := by
      rw [show time = (time - (clock + 1)) + (clock+1) by omega, iterate_add_apply, halt]
      exact halted_iterate (loop out) input final rfl (time - (clock + 1))
    rw [e]
    rfl

end PvsNP.NativeSweepVisitEffects

theorem solution (input : List ℕ) (out k time : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) :
    let row := fun (state : ℕ) (readSymbol : Option ℕ) (writeSymbol : Option (Option ℕ))
      (movement : SignType) (next output : Option ℕ) =>
      ((⟨state, none, [readSymbol]⟩, ⟨.zero, [(writeSymbol, movement)], output, next⟩) : Key × Act)
    let machine : Desc := ⟨1, 3, [
      row 3 (some 2) none .pos (some 2) none,
      row 4 (some 2) none .zero none (some out),
      row 1 (some 0) none .pos (some 1) none,
      row 1 (some 1) none .pos (some 1) none,
      row 2 (some 0) (some (some 1)) .pos (some 1) none,
      row 2 (some 1) (some (some 0)) .pos (some 2) none,
      row 1 (some 3) none .neg (some 3) none,
      row 2 (some 3) none .neg (some 4) none,
      row 3 (some 0) none .neg (some 3) none,
      row 3 (some 1) none .neg (some 3) none,
      row 4 (some 0) none .neg (some 4) none,
      row 4 (some 1) none .neg (some 4) none]⟩
    let initial : SCfg := ⟨some 3, 0,
      [⟨z, left, some 2 :: List.replicate k (some 0) ++ some 3 :: right⟩]⟩
    let clock := 2 * (k + 1) * 2^k
    let c := (stepOut machine input)^[time] (initial, emitted)
    (c.2, c.1.state.isNone) =
      if time ≤ clock then (emitted, false) else (emitted ++ [out], true) := by
  simpa [PvsNP.NativeSweepVisitEffects.wordAt, PvsNP.NativeSweepVisitEffects.checkpoint,
    PvsNP.NativeSweepVisitEffects.config, PvsNP.NativeSweepVisitEffects.backState,
    PvsNP.NativeSweepVisitEffects.bitCell, PvsNP.NativeSweepVisitEffects.lMark,
    PvsNP.NativeSweepVisitEffects.rMark, PvsNP.NativeSweepVisitEffects.loop,
    PvsNP.NativeSweepVisitEffects.row] using
      PvsNP.NativeSweepVisitEffects.run_output_clock input out k time z left right emitted
