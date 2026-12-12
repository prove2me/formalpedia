-- Prove2me | solution 1 for CubicExponentialSum.rsa1024_carmichael_threshold
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T09:35:39.39893+00:00
-- url     : https://prove2.me/submissions/eb2a4783-ebd3-467c-88a5-b41778bcfec2

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Theorems.hex_98.hex_e9.Thm_CubicExponentialSum_prime_gap

open scoped BigOperators

set_option autoImplicit false

namespace CubicThresholdProof

theorem same_mod_three (p q : ℕ) (h : (p * q) % 3 = 1) :
    (p % 3 = 1 ∧ q % 3 = 1) ∨ (p % 3 = 2 ∧ q % 3 = 2) := by
  have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rw [Nat.mul_mod] at h
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
    simp_all

private theorem carmichael_at_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.carmichael p = p - 1 := by
  by_cases h : p = 2
  · subst p
    simpa using (ArithmeticFunction.carmichael_two_pow_of_le_two (n := 1) (by decide))
  · simpa [Nat.totient_prime hp] using (ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp h)

theorem carmichael_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ArithmeticFunction.carmichael (p * q) = Nat.lcm (p - 1) (q - 1) := by
  rw [ArithmeticFunction.carmichael_mul ((Nat.coprime_primes hp hq).2 hne),
    carmichael_at_prime hp, carmichael_at_prime hq]

theorem three_dvd_carmichael_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h : (p * q) % 3 = 1) :
    3 ∣ ArithmeticFunction.carmichael (p * q) ↔ p % 3 = 1 ∧ q % 3 = 1 := by
  rw [carmichael_semiprime hp hq hne, Nat.Prime.dvd_lcm Nat.prime_three]
  have hp' := hp.pos
  have hq' := hq.pos
  obtain h₁ | h₂ := same_mod_three p q h <;> omega

/-- A strict absolute error bound makes the threshold test unambiguous. -/
theorem norm_threshold {w z : ℂ} (herr : ‖z - w‖ < 1 / 32)
    (hw : w = 0 ∨ 1 / 16 ≤ ‖w‖) :
    1 / 32 < ‖z‖ ↔ w ≠ 0 := by
  rcases hw with rfl | h
  · simp only [sub_zero] at herr
    exact ⟨fun h => (not_lt_of_ge herr.le h).elim, fun h => (h rfl).elim⟩
  · have hwne : w ≠ 0 := by
      intro he
      rw [he, norm_zero] at h
      norm_num at h
    have htriangle : ‖w‖ ≤ ‖z - w‖ + ‖z‖ := by
      calc
        ‖w‖ = ‖z - (z - w)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    refine ⟨fun _ => hwne, fun _ => ?_⟩
    linarith

/-- The complete cubic additive sum modulo a positive integer. -/
noncomputable def wave (n : ℕ) [NeZero n] (a : ZMod n) : ℂ :=
  ∑ x : ZMod n, ZMod.stdAddChar (a * x ^ 3)

/-- Cubing permutes the prime field if the prime is two modulo three. -/
theorem cube_bijective_of_mod_three_eq_two (p : ℕ) [Fact p.Prime]
    (hp : p % 3 = 2) : Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have hinv (x : ZMod p) : x ^ (3 * (2 * (p / 3) + 1)) = x := by
    by_cases hx : x = 0
    · rw [hx, zero_pow (by positivity)]
    · have hexp : 3 * (2 * (p / 3) + 1) = (p - 1) * 2 + 1 := by omega
      rw [hexp, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul, pow_one]
  have hleft : Function.LeftInverse (fun x : ZMod p => x ^ (2 * (p / 3) + 1))
      (fun x : ZMod p => x ^ 3) := by
    intro x
    change (x ^ 3) ^ (2 * (p / 3) + 1) = x
    rw [← pow_mul, hinv]
  have hright : Function.RightInverse (fun x : ZMod p => x ^ (2 * (p / 3) + 1))
      (fun x : ZMod p => x ^ 3) := by
    intro x
    change (x ^ (2 * (p / 3) + 1)) ^ 3 = x
    rw [← pow_mul, mul_comm _ 3, hinv]
  exact ⟨hleft.injective, hright.surjective⟩

/-- In the permutation case, a nonzero shift leaves the sum equal to zero. -/
theorem wave_eq_zero_of_mod_three_eq_two (p : ℕ) [Fact p.Prime]
    (hp : p % 3 = 2) {a : ZMod p} (ha : a ≠ 0) : wave p a = 0 := by
  let f : ZMod p → ZMod p := fun x => x ^ 3
  have hψ := (ZMod.isPrimitive_stdAddChar p) ha
  calc
    wave p a = ∑ y : ZMod p, ZMod.stdAddChar (a * y) := by
      exact Fintype.sum_bijective f (cube_bijective_of_mod_three_eq_two p hp) _ _ fun _ => rfl
    _ = 0 := AddChar.sum_eq_zero_of_ne_one hψ

private theorem stdAddChar_natCast {n : ℕ} [NeZero n] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod n) =
      Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  exact_mod_cast ZMod.stdAddChar_coe (N := n) (k : ℤ)

private theorem stdAddChar_mul_val {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p * q)]
    (x : ZMod p) :
    ZMod.stdAddChar ((q : ZMod (p * q)) * (x.val : ZMod (p * q))) = ZMod.stdAddChar x := by
  have hx := stdAddChar_natCast (n := p) x.val
  rw [ZMod.natCast_zmod_val x] at hx
  rw [← Nat.cast_mul, stdAddChar_natCast, hx]
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  congr 1
  field_simp

private theorem stdAddChar_mul_val_right {p q : ℕ} [NeZero p] [NeZero q]
    [NeZero (p * q)] (x : ZMod q) :
    ZMod.stdAddChar ((p : ZMod (p * q)) * (x.val : ZMod (p * q))) = ZMod.stdAddChar x := by
  have hx := stdAddChar_natCast (n := q) x.val
  rw [ZMod.natCast_zmod_val x] at hx
  rw [← Nat.cast_mul, stdAddChar_natCast, hx]
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  congr 1
  field_simp

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

omit [Fact q.Prime] in
theorem crt_modulus_ne_zero_left (h : p.Coprime q) : (q : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp h

omit [Fact p.Prime] in
theorem crt_modulus_ne_zero_right (h : p.Coprime q) : (p : ZMod q) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp h.symm

theorem stdAddChar_crt (h : p.Coprime q) (z : ZMod (p * q)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).1 * (q : ZMod p)⁻¹) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).2 * (p : ZMod q)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let u := (e z).1 * (q : ZMod p)⁻¹
  let v := (e z).2 * (p : ZMod q)⁻¹
  change ZMod.stdAddChar z = ZMod.stdAddChar u * ZMod.stdAddChar v
  have hu : (q : ZMod p) * u = (e z).1 := by
    dsimp only [u]
    rw [mul_left_comm, mul_inv_cancel₀ (crt_modulus_ne_zero_left h), mul_one]
  have hv : (p : ZMod q) * v = (e z).2 := by
    dsimp only [v]
    rw [mul_left_comm, mul_inv_cancel₀ (crt_modulus_ne_zero_right h), mul_one]
  have split : (q : ZMod (p * q)) * (u.val : ZMod (p * q)) + (p : ZMod (p * q)) * (v.val : ZMod (p * q)) = z := by
    apply e.injective
    simp only [map_add, map_mul, map_natCast]
    apply Prod.ext
    · simp [hu]
    · simp [hv]
  calc
    ZMod.stdAddChar z =
        ZMod.stdAddChar ((q : ZMod (p * q)) * (u.val : ZMod (p * q)) + (p : ZMod (p * q)) * (v.val : ZMod (p * q))) :=
      congrArg ZMod.stdAddChar split.symm
    _ = ZMod.stdAddChar u * ZMod.stdAddChar v := by
      rw [AddChar.map_add_eq_mul, stdAddChar_mul_val, stdAddChar_mul_val_right]

theorem wave_mul (h : p.Coprime q) (a : ZMod (p * q)) :
    wave (p * q) a =
      wave p ((ZMod.chineseRemainder h a).1 * (q : ZMod p)⁻¹) *
      wave q ((ZMod.chineseRemainder h a).2 * (p : ZMod q)⁻¹) := by
  classical
  let e := ZMod.chineseRemainder h
  let b := (e a).1 * (q : ZMod p)⁻¹
  let c := (e a).2 * (p : ZMod q)⁻¹
  calc
    wave (p * q) a = ∑ x : ZMod (p * q),
        (ZMod.stdAddChar (b * (e x).1 ^ 3) * ZMod.stdAddChar (c * (e x).2 ^ 3)) := by
      unfold wave
      apply Finset.sum_congr rfl
      intro x _
      simp only [stdAddChar_crt h (a * x ^ 3), ← show e = ZMod.chineseRemainder h from rfl,
        map_mul, map_pow, Prod.fst_mul, Prod.snd_mul,
        b, c]
      congr 2 <;> simp [pow_succ, mul_left_comm, mul_comm]
    _ = ∑ y : ZMod p × ZMod q,
        (ZMod.stdAddChar (b * y.1 ^ 3) * ZMod.stdAddChar (c * y.2 ^ 3)) :=
      e.toEquiv.sum_comp (fun y : ZMod p × ZMod q =>
        ZMod.stdAddChar (b * y.1 ^ 3) * ZMod.stdAddChar (c * y.2 ^ 3))
    _ = wave p b * wave q c := by
      rw [Fintype.sum_prod_type]
      unfold wave
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      symm
      apply Finset.mul_sum

theorem crt_wave_coeff_ne_zero_left (h : p.Coprime q) {a : ZMod (p * q)} (ha : IsUnit a) :
    (ZMod.chineseRemainder h a).1 * (q : ZMod p)⁻¹ ≠ 0 :=
  mul_ne_zero ((ha.map ((RingHom.fst (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder h).toRingHom)).ne_zero)
    (inv_ne_zero (crt_modulus_ne_zero_left h))

theorem crt_wave_coeff_ne_zero_right (h : p.Coprime q) {a : ZMod (p * q)} (ha : IsUnit a) :
    (ZMod.chineseRemainder h a).2 * (p : ZMod q)⁻¹ ≠ 0 :=
  mul_ne_zero ((ha.map ((RingHom.snd (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder h).toRingHom)).ne_zero)
    (inv_ne_zero (crt_modulus_ne_zero_right h))

end CubicThresholdProof

open CubicThresholdProof in
set_option maxRecDepth 4096 in
theorem solution (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (hN : p * q =
      135066410865995223349603216278805969938881475605667027524485143851526510604859533833940287150571909441798207282164471551373680419703964191743046496589274256239341020864383202110372958725762358509643110564073501508187510676594629205563685529475213500852879416377328533906109750544334999811150056977236890927563)
    (a : ZMod (p * q)) (ha : IsUnit a) (z : ℂ)
    (herr : ‖z - (∑ x : ZMod (p * q), ZMod.stdAddChar (a * x ^ 3))‖ < 1 / 32) :
    (1 / 32 : ℝ) < ‖z‖ ↔ 3 ∣ ArithmeticFunction.carmichael (p * q) := by
  have hmod : (p * q) % 3 = 1 := by rw [hN]
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hcop := (Nat.coprime_primes hp hq).2 hne
  have hbit := three_dvd_carmichael_iff hp hq hne hmod
  have hleft := crt_wave_coeff_ne_zero_left hcop ha
  have hright := crt_wave_coeff_ne_zero_right hcop ha
  change ‖z - wave (p * q) a‖ < 1 / 32 at herr
  obtain ⟨hp1, hq1⟩ | ⟨hp2, _⟩ := same_mod_three p q hmod
  · have hpGap : (1 / 4 : ℝ) ≤ ‖wave p _‖ :=
      CubicExponentialSum.prime_gap p hp1 _ hleft
    have hqGap : (1 / 4 : ℝ) ≤ ‖wave q _‖ :=
      CubicExponentialSum.prime_gap q hq1 _ hright
    have hgap : (1 / 16 : ℝ) ≤ ‖wave (p * q) a‖ := by
      rw [wave_mul hcop a, norm_mul]
      calc
        (1 / 16 : ℝ) = (1 / 4) * (1 / 4) := by norm_num
        _ ≤ _ := mul_le_mul hpGap hqGap (by norm_num) (norm_nonneg _)
    have hnonzero : wave (p * q) a ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hgap
      norm_num at hgap
    rw [norm_threshold herr (Or.inr hgap), hbit]
    simp [hnonzero, hp1, hq1]
  · have hzero : wave (p * q) a = 0 := by
      rw [wave_mul hcop a, wave_eq_zero_of_mod_three_eq_two p hp2 hleft, zero_mul]
    have hn1 : p % 3 ≠ 1 := by omega
    rw [norm_threshold herr (Or.inl hzero), hbit]
    simp [hzero, hn1]
