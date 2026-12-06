-- Prove2me | solution 1 for PvsNP.signed_affine_digits_preserve_a_finite_carry_range
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:15.427226+00:00
-- url     : https://prove2.me/submissions/dbfc182d-c240-481e-9f3a-fbc055ef90ca

import Definitions.hex_d7.hex_33.Def_PvsNP_AffineTransportInterfaces

namespace PvsNP.AffineTransportDigits

theorem digits_length (base slope : ℤ) (tape : List (ℤ × ℤ)) (carry : ℤ) :
    (digits base slope tape carry).2.length = tape.length := by
  induction tape with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨t, b⟩
      simp only [digits, List.length_cons, ih]

theorem digits_time (base slope : ℤ) (tape : List (ℤ × ℤ)) (carry : ℤ) :
    (digits base slope tape carry).2.map Prod.fst = tape.map Prod.fst := by
  induction tape with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨t, b⟩
      simp only [digits, List.map_cons, ih]

theorem affine_identity (base slope : ℤ) (tape : List (ℤ × ℤ)) (carry : ℤ) :
    base ^ tape.length * (digits base slope tape carry).1 +
      value base ((digits base slope tape carry).2.map Prod.snd) =
        value base (tape.map Prod.snd) + slope * value base (tape.map Prod.fst) + carry := by
  induction tape with
  | nil => simp [digits, value]
  | cons head tail ih =>
      rcases head with ⟨t, b⟩
      rw [show (digits base slope ((t, b) :: tail) carry).1 =
        (b + slope * t + (digits base slope tail carry).1) / base by rfl]
      simp only [digits, List.map_cons, List.length_cons, value, List.length_map]
      rw [digits_length]
      let total := b + slope * t + (digits base slope tail carry).1
      change base ^ (tail.length + 1) * (total / base) +
        (total % base * base ^ tail.length +
          value base ((digits base slope tail carry).2.map Prod.snd)) = _
      rw [pow_succ]
      have quotient : total % base + base * (total / base) = total := by
        rw [Int.emod_def]
        ring
      dsimp [total] at quotient ⊢
      linear_combination base ^ tail.length * quotient + ih

theorem output_range (base slope : ℤ) (positive : 0 < base)
    (tape : List (ℤ × ℤ)) (carry : ℤ) :
    0 ≤ value base ((digits base slope tape carry).2.map Prod.snd) ∧
      value base ((digits base slope tape carry).2.map Prod.snd) < base ^ tape.length := by
  induction tape with
  | nil => simp [digits, value]
  | cons head tail ih =>
      rcases head with ⟨t, b⟩
      let total := b + slope * t + (digits base slope tail carry).1
      have nonnegative := Int.emod_nonneg total (ne_of_gt positive)
      have below := Int.emod_lt_of_pos total positive
      have width : 0 < base ^ tail.length := pow_pos positive _
      simp only [digits, List.map_cons, value, List.length_map, List.length_cons]
      rw [digits_length, pow_succ]
      change 0 ≤ total % base * base ^ tail.length +
          value base ((digits base slope tail carry).2.map Prod.snd) ∧
        total % base * base ^ tail.length +
          value base ((digits base slope tail carry).2.map Prod.snd) <
            base ^ tail.length * base
      constructor
      · exact add_nonneg (mul_nonneg nonnegative width.le) ih.1
      · have digitBound : total % base + 1 ≤ base := by omega
        have widthBound := mul_le_mul_of_nonneg_right digitBound width.le
        rw [add_mul, one_mul] at widthBound
        rw [mul_comm (base ^ tail.length) base]
        omega

/-- The emitted address is the affine value reduced to the chosen digit width. -/
theorem address_mod (base slope : ℤ) (positive : 0 < base)
    (tape : List (ℤ × ℤ)) (carry : ℤ) :
    value base ((digits base slope tape carry).2.map Prod.snd) =
      (value base (tape.map Prod.snd) + slope * value base (tape.map Prod.fst) + carry) %
        base ^ tape.length := by
  rw [← affine_identity base slope tape carry, add_comm, Int.add_mul_emod_self_left]
  exact (Int.emod_eq_of_lt (output_range base slope positive tape carry).1
    (output_range base slope positive tape carry).2).symm

theorem local_carry_bound (base slope t b carry : ℤ) (positive : 0 < base)
    (tRange : 0 ≤ t ∧ t < base) (bRange : 0 ≤ b ∧ b < base)
    (carryRange : min 0 slope ≤ carry ∧ carry ≤ max 0 slope) :
    min 0 slope ≤ (b + slope * t + carry) / base ∧
      (b + slope * t + carry) / base ≤ max 0 slope := by
  suffices bounds : min 0 slope * base ≤ b + slope * t + carry ∧
      b + slope * t + carry < (max 0 slope + 1) * base by
    exact ⟨(Int.le_ediv_iff_mul_le positive).mpr bounds.1,
      Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul positive).mpr bounds.2)⟩
  by_cases slopeSign : 0 ≤ slope
  · rw [min_eq_left slopeSign, max_eq_right slopeSign] at carryRange ⊢
    have multBound := mul_le_mul_of_nonneg_left (show t ≤ base - 1 by omega) slopeSign
    rw [mul_sub, mul_one] at multBound
    constructor
    · have := mul_nonneg slopeSign tRange.1
      omega
    · rw [add_mul, one_mul]
      omega
  · have negative : slope ≤ 0 := by omega
    rw [min_eq_right negative, max_eq_left negative] at carryRange ⊢
    have multBound := mul_le_mul_of_nonpos_left (show t ≤ base - 1 by omega) negative
    rw [mul_sub, mul_one] at multBound
    constructor
    · omega
    · have := mul_nonpos_of_nonpos_of_nonneg negative tRange.1
      omega

variable {State : Type*}

def eval (step : ℕ → State → ℤ → ℤ → State) :
    ℕ → State → List (ℤ × ℤ) → State
  | _, state, [] => state
  | layer, state, (t, addr) :: tail => eval step (layer + 1) (step layer state t addr) tail

/-- A high-first scan updates a table indexed by the carry at its current boundary. -/
def readHigh (base slope : ℤ) (step : ℕ → State → ℤ → ℤ → State) :
    ℕ → (ℤ → State) → List (ℤ × ℤ) → ℤ → State
  | _, states, [], carry => states carry
  | layer, states, (t, b) :: tail, carry =>
    readHigh base slope step (layer + 1) (fun fromLow =>
      let total := b + slope * t + fromLow
      step layer (states (total / base)) t (total % base)) tail carry

theorem readHigh_correct (base slope : ℤ) (step : ℕ → State → ℤ → ℤ → State)
    (tape : List (ℤ × ℤ)) (carry : ℤ) (layer : ℕ) (states : ℤ → State) :
    readHigh base slope step layer states tape carry =
      eval step layer (states (digits base slope tape carry).1) (digits base slope tape carry).2 := by
  induction tape generalizing layer states with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨t, b⟩
      rw [readHigh, ih]
      rfl

abbrev Digit (base : ℤ) := {i : ℤ // 0 ≤ i ∧ i < base}

abbrev Carry (slope : ℤ) := ↥(Finset.Icc (min 0 slope) (max 0 slope))

theorem card_carry (slope : ℤ) : Fintype.card (Carry slope) = slope.natAbs + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  by_cases nonnegative : 0 ≤ slope
  · rw [min_eq_left nonnegative, max_eq_right nonnegative]
    omega
  · have nonpositive : slope ≤ 0 := by omega
    rw [min_eq_right nonpositive, max_eq_left nonpositive]
    omega

def rawDigits {base : ℤ} (tape : List (Digit base × Digit base)) : List (ℤ × ℤ) :=
  tape.map fun (t, b) => (t.val, b.val)

/-- The scan uses only the finite interval of carry states. -/
def readFinite (base slope : ℤ) (positive : 0 < base) (step : ℕ → State → ℤ → ℤ → State) :
    ℕ → (Carry slope → State) → List (Digit base × Digit base) → Carry slope → State
  | _, states, [], carry => states carry
  | layer, states, (t, b) :: tail, carry =>
    readFinite base slope positive step (layer + 1) (fun fromLow =>
      let total := b.val + slope * t.val + fromLow.val
      let inRange := local_carry_bound base slope t.val b.val fromLow.val positive
        t.property b.property (Finset.mem_Icc.mp fromLow.property)
      step layer (states ⟨total / base, Finset.mem_Icc.mpr inRange⟩) t.val (total % base)) tail carry

theorem readFinite_correct (base slope : ℤ) (positive : 0 < base)
    (step : ℕ → State → ℤ → ℤ → State) (tape : List (Digit base × Digit base))
    (carry : Carry slope) (layer : ℕ) (states : Carry slope → State) (wide : ℤ → State)
    (agree : ∀ c, states c = wide c.val) :
    readFinite base slope positive step layer states tape carry =
      readHigh base slope step layer wide (rawDigits tape) carry.val := by
  induction tape generalizing layer states wide with
  | nil => exact agree carry
  | cons head tail ih =>
      rcases head with ⟨t, b⟩
      simp only [readFinite, rawDigits, List.map_cons, readHigh]
      apply ih
      intro c
      simp only [agree]

theorem readFinite_evaluates_digits (base slope : ℤ) (positive : 0 < base)
    (step : ℕ → State → ℤ → ℤ → State) (tape : List (Digit base × Digit base))
    (carry : Carry slope) (layer : ℕ) (initial : State) :
    readFinite base slope positive step layer (fun _ => initial) tape carry =
      eval step layer initial (digits base slope (rawDigits tape) carry.val).2 := by
  rw [readFinite_correct base slope positive step tape carry layer _ (fun _ => initial) (fun _ => rfl)]
  exact readHigh_correct base slope step (rawDigits tape) carry.val layer (fun _ => initial)

end PvsNP.AffineTransportDigits

theorem solution (base slope : ℤ) (positive : 0 < base) :
    (Finset.Icc (min 0 slope) (max 0 slope)).card = slope.natAbs + 1 ∧
    (∀ t b carry : ℤ, (0 ≤ t ∧ t < base) → (0 ≤ b ∧ b < base) →
      (min 0 slope ≤ carry ∧ carry ≤ max 0 slope) →
      min 0 slope ≤ (b + slope * t + carry) / base ∧
        (b + slope * t + carry) / base ≤ max 0 slope) ∧
    (∀ (tape : List (ℤ × ℤ)) (carry : ℤ),
      PvsNP.AffineTransportDigits.value base
        ((PvsNP.AffineTransportDigits.digits base slope tape carry).2.map Prod.snd) =
      (PvsNP.AffineTransportDigits.value base (tape.map Prod.snd) +
        slope * PvsNP.AffineTransportDigits.value base (tape.map Prod.fst) + carry) %
        base ^ tape.length) := by
  refine ⟨?_,
    fun t b carry => PvsNP.AffineTransportDigits.local_carry_bound base slope t b carry positive,
    PvsNP.AffineTransportDigits.address_mod base slope positive⟩
  simpa only [PvsNP.AffineTransportDigits.Carry, Fintype.card_coe] using
    PvsNP.AffineTransportDigits.card_carry slope
