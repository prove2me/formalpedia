-- Prove2me | solution 2 for Beal_Conjecture_finite_bases
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-12T21:07:24.676679+00:00
-- url     : https://prove2.me/submissions/e7e2d45b-b1f2-491a-bb8d-ad5c99995073
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_b6.hex_53.Thm_abc_conjecture

-- vendored from Solutions.Lib.BealBounded
section Solutions_Lib_BealBounded

namespace P2mLib.Beal

/-- Exponent arithmetic: exponents at least 3, not all equal to 3, satisfy
`12 (yz + xz + xy) ≤ 11 xyz`, i.e. `1/x + 1/y + 1/z ≤ 11/12`. -/
private lemma beal_exp (x y z : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (h : ¬ (x = 3 ∧ y = 3 ∧ z = 3)) :
    12 * (y * z + x * z + x * y) ≤ 11 * (x * y * z) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hz
  have : 0 < u + v + w := by
    by_contra h0
    exact h ⟨by omega, by omega, by omega⟩
  nlinarith [Nat.zero_le u, Nat.zero_le v, Nat.zero_le w, Nat.zero_le (u*v), Nat.zero_le (u*w),
    Nat.zero_le (v*w), Nat.zero_le (u*v*w), Nat.zero_le (u*u), Nat.zero_le (v*v), Nat.zero_le (w*w)]

/-- A prime dividing two of the bases divides the third, so `gcd = 1` makes them pairwise coprime. -/
private lemma beal_coprime (a b c x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : a ^ x + b ^ y = c ^ z) (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c := by
  have key : ∀ p, p.Prime → p ∣ a → p ∣ b → p ∣ c → False := fun p hp h1 h2 h3 => by
    have : p ∣ Nat.gcd (Nat.gcd a b) c := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
    rw [hg] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨Nat.coprime_of_dvd fun p hp h1 h2 => ?_, Nat.coprime_of_dvd fun p hp h1 h2 => ?_,
    Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  · refine key p hp h1 h2 (hp.dvd_of_dvd_pow (n := z) ?_)
    rw [← h]
    exact dvd_add (dvd_pow h1 hx.ne') (dvd_pow h2 hy.ne')
  · -- p ∣ b, p ∣ c ⇒ p ∣ a^x
    have : p ∣ a ^ x := by
      have h3 : p ∣ a ^ x + b ^ y := h ▸ dvd_pow h2 hz.ne'
      exact (Nat.dvd_add_left (dvd_pow h1 hy.ne')).mp h3
    exact key p hp (hp.dvd_of_dvd_pow this) h1 h2
  · have : p ∣ b ^ y := by
      have h3 : p ∣ a ^ x + b ^ y := h ▸ dvd_pow h2 hz.ne'
      exact (Nat.dvd_add_right (dvd_pow h1 hx.ne')).mp h3
    exact key p hp h1 (hp.dvd_of_dvd_pow this) h2

/-- Core: the bases of a coprime Beal solution with all exponents at least 3 are bounded. -/
theorem beal_bounded : ∃ M : ℕ, ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z → a ^ x + b ^ y = c ^ z → Nat.gcd (Nat.gcd a b) c = 1 →
    a ≤ M ∧ b ≤ M ∧ c ≤ M := by
  obtain ⟨M, hM⟩ := ((abc_conjecture (1 / 22) (by norm_num)).image fun t => t.2.2).bddAbove
  refine ⟨M, fun a b c x y z ha hb hc hx hy hz h hg => ?_⟩
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hz0 : 0 < z := by omega
  obtain ⟨hab, hbc, hac⟩ := beal_coprime a b c x y z hx0 hy0 hz0 h hg
  have hA : 0 < a ^ x := by positivity
  have hB : 0 < b ^ y := by positivity
  have hC : 0 < c ^ z := by positivity
  have hAC : a ^ x ≤ c ^ z := by omega
  have hBC : b ^ y ≤ c ^ z := by omega
  have hcM : c ^ z ≤ M := by
    by_cases hexc : ((c ^ z : ℕ) : ℝ) > (radical (a ^ x * b ^ y * c ^ z) : ℝ) ^ (1 + 1 / 22 : ℝ)
    · apply hM
      refine ⟨(a ^ x, b ^ y, c ^ z), ?_, rfl⟩
      exact ⟨hA, hB, hC, hab.pow _ _, hbc.pow _ _, hac.pow _ _, h, hexc⟩
    · exfalso
      have hnotall : ¬ (x = 3 ∧ y = 3 ∧ z = 3) := by
        rintro ⟨rfl, rfl, rfl⟩
        have := fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne'
        exact this h
      have hexp := beal_exp x y z hx hy hz hnotall
      -- radical ∣ abc
      have hrad : radical (a ^ x * b ^ y * c ^ z) ≤ a * b * c := by
        have e : (a ^ x * b ^ y * c ^ z).primeFactors = (a * b * c).primeFactors := by
          rw [Nat.primeFactors_mul (by positivity) (by positivity),
            Nat.primeFactors_mul (by positivity) (by positivity),
            Nat.primeFactors_mul (by positivity) (by positivity),
            Nat.primeFactors_mul (by positivity) (by positivity),
            Nat.primeFactors_pow _ hx0.ne', Nat.primeFactors_pow _ hy0.ne',
            Nat.primeFactors_pow _ hz0.ne']
        unfold radical
        rw [e]
        exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
      have h22 : (c ^ z) ^ 22 ≤ (a * b * c) ^ 23 := by
        have h1 : ((c ^ z : ℕ) : ℝ) ≤ (radical (a ^ x * b ^ y * c ^ z) : ℝ) ^ (1 + 1 / 22 : ℝ) :=
          not_lt.mp hexc
        have h2 := pow_le_pow_left₀ (by positivity) h1 22
        have h3 : (1 + 1 / 22 : ℝ) * ((22 : ℕ) : ℝ) = ((23 : ℕ) : ℝ) := by norm_num
        rw [← Real.rpow_natCast ((radical (a ^ x * b ^ y * c ^ z) : ℝ) ^ (1 + 1 / 22 : ℝ)) 22,
          ← Real.rpow_mul (Nat.cast_nonneg _), h3, Real.rpow_natCast] at h2
        have h4 : (radical (a ^ x * b ^ y * c ^ z)) ^ 23 ≤ (a * b * c) ^ 23 :=
          Nat.pow_le_pow_left hrad 23
        have h5 : (c ^ z) ^ 22 ≤ (radical (a ^ x * b ^ y * c ^ z)) ^ 23 := by exact_mod_cast h2
        exact h5.trans h4
      have hs : (a * b * c) ^ (x * y * z) ≤ (c ^ z) ^ (y * z + x * z + x * y) := by
        have e : (a * b * c) ^ (x * y * z) =
            (a ^ x) ^ (y * z) * (b ^ y) ^ (x * z) * (c ^ z) ^ (x * y) := by ring
        rw [e, pow_add, pow_add]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hAC _)
          (Nat.pow_le_pow_left hBC _)) le_rfl
      have hC2 : 1 < c ^ z := by
        have := Nat.one_le_iff_ne_zero.mpr hA.ne'
        have := Nat.one_le_iff_ne_zero.mpr hB.ne'
        omega
      have hmain : (c ^ z) ^ (22 * (x * y * z)) ≤ (c ^ z) ^ (23 * (y * z + x * z + x * y)) := by
        calc (c ^ z) ^ (22 * (x * y * z)) = ((c ^ z) ^ 22) ^ (x * y * z) := by rw [pow_mul]
          _ ≤ ((a * b * c) ^ 23) ^ (x * y * z) := Nat.pow_le_pow_left h22 _
          _ = ((a * b * c) ^ (x * y * z)) ^ 23 := by ring
          _ ≤ ((c ^ z) ^ (y * z + x * z + x * y)) ^ 23 := Nat.pow_le_pow_left hs _
          _ = _ := by ring
      have hle := (Nat.pow_le_pow_iff_right hC2).mp hmain
      have hp : 0 < x * y * z := by positivity
      generalize x * y * z = p at *
      generalize y * z + x * z + x * y = s at *
      omega
  exact ⟨(Nat.le_self_pow hx0.ne' a).trans (hAC.trans hcM),
    (Nat.le_self_pow hy0.ne' b).trans (hBC.trans hcM),
    (Nat.le_self_pow hz0.ne' c).trans hcM⟩

end P2mLib.Beal

end Solutions_Lib_BealBounded

theorem solution :
  {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
     (∃ x y z : ℕ, 2 < x ∧ 2 < y ∧ 2 < z ∧ t.1 ^ x + t.2.1 ^ y = t.2.2 ^ z) ∧
     Finset.gcd ({t.1, t.2.1, t.2.2} : Finset ℕ) id = 1}.Finite := by
  obtain ⟨M, hM⟩ := P2mLib.Beal.beal_bounded
  refine ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, ⟨x, y, z, hx, hy, hz, h⟩, hg⟩
  have hg' : Nat.gcd (Nat.gcd a b) c = 1 := by
    have : Finset.gcd ({a, b, c} : Finset ℕ) id = Nat.gcd (Nat.gcd a b) c := by
      simp [Finset.gcd_insert]
      exact (Nat.gcd_assoc a b c).symm
    simpa [this] using hg
  obtain ⟨h1, h2, h3⟩ := hM a b c x y z ha hb hc hx hy hz h hg'
  exact ⟨h1, h2, h3⟩
