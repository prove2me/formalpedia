-- Prove2me | solution 1 for LefebvreVariations.ramanujan_cosine_series_modulus_six
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:00:01.245366+00:00
-- url     : https://prove2.me/submissions/2cec6eab-8d03-4bee-a95e-5c79f80a4bf2

import Mathlib

open Real

namespace Ram6W

lemma cos_formula (m : ℕ) : Real.cos (π * (m : ℝ) ^ 2 / 6) =
    if 6 ∣ m then 1 else if 3 ∣ m then 0 else if 2 ∣ m then -1/2 else Real.sqrt 3 / 2 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ m = 6 * q + r :=
    ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 6).symm⟩
  have e : π * ((6 * q + r : ℕ) : ℝ) ^ 2 / 6 = π * (r : ℝ) ^ 2 / 6 + ((3 * q ^ 2 + q * r : ℕ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [e, Real.cos_add_nat_mul_two_pi]
  have c23 : Real.cos (2 * π / 3) = -1/2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  interval_cases r
  · simp
  · have h1 : ¬ 6 ∣ 6 * q + 1 := by omega
    have h2 : ¬ 3 ∣ 6 * q + 1 := by omega
    have h3 : ¬ 2 ∣ 6 * q + 1 := by omega
    simp only [h1, h2, h3, if_false]
    rw [show π * ((1 : ℕ) : ℝ) ^ 2 / 6 = π / 6 by push_cast; ring, Real.cos_pi_div_six]
  · have h1 : ¬ 6 ∣ 6 * q + 2 := by omega
    have h2 : ¬ 3 ∣ 6 * q + 2 := by omega
    have h3 : 2 ∣ 6 * q + 2 := by omega
    simp only [h1, h2, h3, if_false, if_true]
    rw [show π * ((2 : ℕ) : ℝ) ^ 2 / 6 = 2 * π / 3 by push_cast; ring, c23]
  · have h1 : ¬ 6 ∣ 6 * q + 3 := by omega
    have h2 : 3 ∣ 6 * q + 3 := by omega
    simp only [h1, h2, if_false, if_true]
    rw [show π * ((3 : ℕ) : ℝ) ^ 2 / 6 = π / 2 + π by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_two]
    simp
  · have h1 : ¬ 6 ∣ 6 * q + 4 := by omega
    have h2 : ¬ 3 ∣ 6 * q + 4 := by omega
    have h3 : 2 ∣ 6 * q + 4 := by omega
    simp only [h1, h2, h3, if_false, if_true]
    rw [show π * ((4 : ℕ) : ℝ) ^ 2 / 6 = 2 * π / 3 + ((1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, c23]
  · have h1 : ¬ 6 ∣ 6 * q + 5 := by omega
    have h2 : ¬ 3 ∣ 6 * q + 5 := by omega
    have h3 : ¬ 2 ∣ 6 * q + 5 := by omega
    simp only [h1, h2, h3, if_false]
    rw [show π * ((5 : ℕ) : ℝ) ^ 2 / 6 = π / 6 + ((2 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_six]

noncomputable def e (k : ℕ) (m : ℕ) : ℝ := if k ∣ m then 1 / (m : ℝ) ^ 2 else 0

lemma hasSum_e (k : ℕ) (hk : 0 < k) : HasSum (e k) (1 / (k : ℝ) ^ 2 * (π ^ 2 / 6)) := by
  have hinj : Function.Injective (fun n : ℕ => k * n) := fun a b h => by
    simpa [hk.ne'] using h
  rw [← hinj.hasSum_iff]
  · have : (e k ∘ fun n => k * n) = fun n : ℕ => 1 / (k : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by
      funext n
      simp only [Function.comp, e, dvd_mul_right, if_true]
      push_cast
      rw [mul_pow, one_div_mul_one_div]
    rw [this]
    exact hasSum_zeta_two.mul_left _
  · intro m hm
    simp only [e]
    rw [if_neg]
    rintro ⟨c, rfl⟩
    exact hm ⟨c, rfl⟩

end Ram6W

open Ram6W in
theorem solution :
    HasSum (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / 6) / ((n : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 6
        - Real.pi ^ 2 / Real.sqrt 6
          * ∑ r ∈ Finset.Icc (1 : ℕ) 6,
              (r : ℝ) / 6 * (1 - (r : ℝ) / 6)
                * Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / 6)) := by
  set s3 := Real.sqrt 3 with hs3d
  set g : ℕ → ℝ := fun m => Real.cos (π * (m : ℝ) ^ 2 / 6) / (m : ℝ) ^ 2 with hg
  have hdecomp : g = fun m => s3 / 2 * e 1 m - (s3 / 2 + 1 / 2) * e 2 m - s3 / 2 * e 3 m
      + (s3 / 2 + 3 / 2) * e 6 m := by
    funext m
    simp only [hg, e, cos_formula, one_dvd, if_true]
    by_cases h6 : 6 ∣ m
    · have h2 : 2 ∣ m := dvd_trans (by norm_num) h6
      have h3 : 3 ∣ m := dvd_trans (by norm_num) h6
      simp only [h6, h2, h3, if_true]; ring
    · by_cases h3 : 3 ∣ m
      · have h2 : ¬ 2 ∣ m := by omega
        simp only [h6, h2, h3, if_true, if_false]; ring
      · by_cases h2 : 2 ∣ m
        · simp only [h6, h2, h3, if_true, if_false]; ring
        · simp only [h6, h2, h3, if_false]; ring
  have hS := ((((hasSum_e 1 (by norm_num)).mul_left (s3 / 2)).sub
      ((hasSum_e 2 (by norm_num)).mul_left (s3 / 2 + 1 / 2))).sub
      ((hasSum_e 3 (by norm_num)).mul_left (s3 / 2))).add ((hasSum_e 6 (by norm_num)).mul_left (s3 / 2 + 3 / 2))
  rw [← hdecomp] at hS
  have hg0 : g 0 = 0 := by simp [hg]
  have hshift : HasSum (fun n : ℕ => g (n + 1)) (s3 / 2 * (1 / ((1:ℕ):ℝ) ^ 2 * (π ^ 2 / 6)) - (s3 / 2 + 1 / 2) * (1 / ((2:ℕ):ℝ) ^ 2 * (π ^ 2 / 6)) - s3 / 2 * (1 / ((3:ℕ):ℝ) ^ 2 * (π ^ 2 / 6)) + (s3 / 2 + 3 / 2) * (1 / ((6:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))) := by
    have := (hasSum_nat_add_iff' 1).mpr hS
    simpa [hg0] using this
  have hfun : (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / 6) / ((n : ℝ) + 1) ^ 2) =
      fun n : ℕ => g (n + 1) := by
    funext n; simp [hg]
  rw [hfun]
  have hval : (Real.pi ^ 2 / 6
        - Real.pi ^ 2 / Real.sqrt 6
          * ∑ r ∈ Finset.Icc (1 : ℕ) 6,
              (r : ℝ) / 6 * (1 - (r : ℝ) / 6)
                * Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / 6)) = (s3 / 2 * (1 / ((1:ℕ):ℝ) ^ 2 * (π ^ 2 / 6)) - (s3 / 2 + 1 / 2) * (1 / ((2:ℕ):ℝ) ^ 2 * (π ^ 2 / 6)) - s3 / 2 * (1 / ((3:ℕ):ℝ) ^ 2 * (π ^ 2 / 6)) + (s3 / 2 + 3 / 2) * (1 / ((6:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))) := by
    have hIcc : Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    set s2 := Real.sqrt 2 with hs2d
    have h2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 = s2 * s3 := by
      rw [hs2d, hs3d, ← Real.sqrt_mul (by norm_num)]; norm_num
    have hs2p : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    have hs3p : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
    have sA : Real.sin (π / 4 + π / 6) = s2 * s3 / 4 + s2 / 4 := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
      ring
    have sB : Real.sin (π / 4 + 2 * π / 3) = s2 * s3 / 4 - s2 / 4 := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four,
        show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
        Real.sin_pi_div_three, Real.cos_pi_div_three]
      ring
    have t1 : Real.sin (π / 4 + π * (1 : ℝ) ^ 2 / 6) = s2 * s3 / 4 + s2 / 4 := by
      rw [show π / 4 + π * (1 : ℝ) ^ 2 / 6 = π / 4 + π / 6 by ring, sA]
    have t2 : Real.sin (π / 4 + π * (2 : ℝ) ^ 2 / 6) = s2 * s3 / 4 - s2 / 4 := by
      rw [show π / 4 + π * (2 : ℝ) ^ 2 / 6 = π / 4 + 2 * π / 3 by ring, sB]
    have t3 : Real.sin (π / 4 + π * (3 : ℝ) ^ 2 / 6) = -(s2 / 2) := by
      rw [show π / 4 + π * (3 : ℝ) ^ 2 / 6 = π / 4 + π / 2 + π by ring, Real.sin_add_pi,
        Real.sin_add_pi_div_two, Real.cos_pi_div_four]
    have t4 : Real.sin (π / 4 + π * (4 : ℝ) ^ 2 / 6) = s2 * s3 / 4 - s2 / 4 := by
      rw [show π / 4 + π * (4 : ℝ) ^ 2 / 6 = (π / 4 + 2 * π / 3) + ((1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, sB]
    have t5 : Real.sin (π / 4 + π * (5 : ℝ) ^ 2 / 6) = s2 * s3 / 4 + s2 / 4 := by
      rw [show π / 4 + π * (5 : ℝ) ^ 2 / 6 = (π / 4 + π / 6) + ((2 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, sA]
    rw [t1, t2, t3, t4, t5, h6]
    field_simp
    push_cast
    ring_nf
    rw [h3]
    ring
  rw [hval]; exact hshift
