-- Prove2me | solution 1 for LL_SquareWave1124.leaf_smoothed_square_wave_series
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T20:24:34.144677+00:00
-- url     : https://prove2.me/submissions/b7db5cae-814a-40e2-942a-53b2a8f05ea2

import Mathlib
import Definitions.hex_38.hex_c8.Def_LL_SquareWave1124_sqW
import Definitions.hex_b4.hex_cf.Def_LL_SquareWave1124_eC

namespace Sol_LL_SquareWave1124_series

open LL_SquareWave1124

noncomputable section

lemma eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_norm (a : ℝ) : ‖eC a‖ = 1 := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eC_sub_one (a : ℝ) : ‖eC a - 1‖ ≤ 2 * Real.pi * |a| := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) = Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) by
    push_cast; ring]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

def bb (t : ℝ) : ℝ := t ^ 2 - t + 6⁻¹

def P (y : ℝ) : ℝ := bb (Int.fract y)

lemma P_int_add (m : ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : P (m + t) = bb t := by
  unfold P
  rcases lt_or_eq_of_le h1 with h | h
  · rw [Int.fract_intCast_add, Int.fract_eq_self.2 ⟨h0, h⟩]
  · subst h
    rw [Int.fract_intCast_add, Int.fract_one]
    unfold bb
    norm_num

lemma hasSum_P (y : ℝ) :
    HasSum (fun n : ℤ => 1 / (n : ℂ) ^ 2 * eC (n * y)) (2 * (Real.pi : ℂ) ^ 2 * (P y : ℂ)) := by
  have hx : Int.fract y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (le_refl 2) hx
  have hb : bernoulliFun 2 (Int.fract y) = P y := by rw [bernoulliFun_two]; rfl
  rw [hb] at h
  convert h using 1
  · ext n
    rw [fourier_coe_apply]
    congr 1
    unfold eC
    have e1 : (2 * (Real.pi : ℂ) * Complex.I * ((n * y : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((Int.fract y : ℝ) : ℂ) / ((1 : ℝ) : ℂ) +
          ((n * ⌊y⌋ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Int.fract]; push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [Nat.factorial_two]
    push_cast
    linear_combination (2 * (Real.pi : ℂ) ^ 2 * (P y : ℂ)) * Complex.I_sq

theorem leaf_smoothed_square_wave_series :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      ∃ c : ℤ → ℂ, (∀ h : ℤ, ‖c h‖ ≤ C * sqW Δ h) ∧
        ∀ x : ℝ, ∃ T : ℂ,
          (Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ → T = (-1 : ℂ) ^ ⌊x⌋) ∧
          HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) T := by
  refine ⟨1, one_pos, fun Δ hΔ hΔ4 => ?_⟩
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set κ : ℂ := ((-(1 / Δ) / (2 * Real.pi ^ 2) : ℝ) : ℂ) with hκ
  set s1 : ℝ := Δ / 2 with hs1
  set s2 : ℝ := -(Δ / 2) with hs2
  set s3 : ℝ := -(1 / 2) + Δ / 2 with hs3
  set s4 : ℝ := -(1 / 2) - Δ / 2 with hs4
  set c : ℤ → ℂ := fun n => κ * (1 / (n : ℂ) ^ 2) *
    (eC (n * s1) - eC (n * s2) - eC (n * s3) + eC (n * s4)) with hc
  refine ⟨c, ?_, ?_⟩
  · -- coefficient bound
    intro n
    rw [one_mul]
    by_cases hn : n = 0
    · subst hn
      simp [hc, sqW]
    · unfold sqW
      rw [if_neg hn]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      set H : ℝ := |(n : ℝ)| with hH
      have hHpos : 0 < H := abs_pos.2 hnR
      have hn2 : (n : ℝ) ^ 2 = H ^ 2 := (sq_abs _).symm
      -- factorisation of the bracket
      have hfac : eC (n * s1) - eC (n * s2) - eC (n * s3) + eC (n * s4) =
          (eC (n * s1) - eC (n * s2)) * (1 - eC (-((n : ℝ) / 2))) := by
        have e3 : (n : ℝ) * s3 = n * s1 + -((n : ℝ) / 2) := by rw [hs3, hs1]; ring
        have e4 : (n : ℝ) * s4 = n * s2 + -((n : ℝ) / 2) := by rw [hs4, hs2]; ring
        rw [e3, e4, eC_add, eC_add]
        ring
      have hA1 : ‖1 - eC (-((n : ℝ) / 2))‖ ≤ 2 := by
        calc ‖1 - eC (-((n : ℝ) / 2))‖ ≤ ‖(1 : ℂ)‖ + ‖eC (-((n : ℝ) / 2))‖ := norm_sub_le _ _
          _ = 2 := by rw [eC_norm, norm_one]; norm_num
      have hB1 : ‖eC (n * s1) - eC (n * s2)‖ ≤ 2 := by
        calc ‖eC (n * s1) - eC (n * s2)‖ ≤ ‖eC (n * s1)‖ + ‖eC (n * s2)‖ := norm_sub_le _ _
          _ = 2 := by rw [eC_norm, eC_norm]; norm_num
      have hB2 : ‖eC (n * s1) - eC (n * s2)‖ ≤ 2 * Real.pi * H * Δ := by
        have : eC (n * s1) - eC (n * s2) = (eC (n * s1) - 1) - (eC (n * s2) - 1) := by ring
        rw [this]
        calc ‖(eC (n * s1) - 1) - (eC (n * s2) - 1)‖ ≤ ‖eC (n * s1) - 1‖ + ‖eC (n * s2) - 1‖ :=
              norm_sub_le _ _
          _ ≤ 2 * Real.pi * |(n : ℝ) * s1| + 2 * Real.pi * |(n : ℝ) * s2| :=
              add_le_add (eC_sub_one _) (eC_sub_one _)
          _ = 2 * Real.pi * H * Δ := by
              rw [hs1, hs2, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Δ / 2), ← hH]
              ring
      have hnorm : ‖c n‖ = (1 / Δ) / (2 * Real.pi ^ 2) * (1 / H ^ 2) *
          (‖eC (n * s1) - eC (n * s2)‖ * ‖1 - eC (-((n : ℝ) / 2))‖) := by
        simp only [hc]
        rw [hfac, norm_mul, norm_mul, norm_mul, hκ, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by have : 0 < 1 / Δ := by positivity
                         have : 0 < 2 * Real.pi ^ 2 := by positivity
                         exact div_neg_of_neg_of_pos (by linarith) this),
          norm_div, norm_one, norm_pow, Complex.norm_intCast, ← hH]
        ring
      have hX0 : 0 ≤ ‖eC (n * s1) - eC (n * s2)‖ := norm_nonneg _
      have hY0 : 0 ≤ ‖1 - eC (-((n : ℝ) / 2))‖ := norm_nonneg _
      rw [hnorm, hn2]
      refine le_min ?_ ?_
      · -- `≤ 1/|n|`
        have hprod : ‖eC (n * s1) - eC (n * s2)‖ * ‖1 - eC (-((n : ℝ) / 2))‖ ≤
            2 * Real.pi * H * Δ * 2 :=
          mul_le_mul hB2 hA1 hY0 (by positivity)
        calc (1 / Δ) / (2 * Real.pi ^ 2) * (1 / H ^ 2) *
              (‖eC (n * s1) - eC (n * s2)‖ * ‖1 - eC (-((n : ℝ) / 2))‖)
            ≤ (1 / Δ) / (2 * Real.pi ^ 2) * (1 / H ^ 2) * (2 * Real.pi * H * Δ * 2) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 2 / Real.pi * (1 / H) := by field_simp
          _ ≤ 1 * (1 / H) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [div_le_one hpi]; linarith
          _ = 1 / H := one_mul _
      · -- `≤ 1/(Δ n²)`
        have hprod : ‖eC (n * s1) - eC (n * s2)‖ * ‖1 - eC (-((n : ℝ) / 2))‖ ≤ 2 * 2 :=
          mul_le_mul hB1 hA1 hY0 (by norm_num)
        calc (1 / Δ) / (2 * Real.pi ^ 2) * (1 / H ^ 2) *
              (‖eC (n * s1) - eC (n * s2)‖ * ‖1 - eC (-((n : ℝ) / 2))‖)
            ≤ (1 / Δ) / (2 * Real.pi ^ 2) * (1 / H ^ 2) * (2 * 2) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 2 / Real.pi ^ 2 * (1 / (Δ * H ^ 2)) := by field_simp
          _ ≤ 1 * (1 / (Δ * H ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [div_le_one (by positivity)]; nlinarith
          _ = 1 / (Δ * H ^ 2) := one_mul _
  · intro x
    set u : ℝ := x / 2 with hu
    have H1 := hasSum_P (u + s1)
    have H2 := hasSum_P (u + s2)
    have H3 := hasSum_P (u + s3)
    have H4 := hasSum_P (u + s4)
    have HH := (((H1.sub H2).sub H3).add H4).mul_left κ
    refine ⟨κ * (2 * (Real.pi : ℂ) ^ 2 * (P (u + s1) : ℂ) - 2 * (Real.pi : ℂ) ^ 2 * (P (u + s2) : ℂ) -
      2 * (Real.pi : ℂ) ^ 2 * (P (u + s3) : ℂ) + 2 * (Real.pi : ℂ) ^ 2 * (P (u + s4) : ℂ)), ?_, ?_⟩
    rotate_left
    · have hfun : ∀ n : ℤ, c n * eC ((n : ℝ) / 2 * x) =
          κ * (1 / (n : ℂ) ^ 2 * eC (n * (u + s1)) - 1 / (n : ℂ) ^ 2 * eC (n * (u + s2)) -
            1 / (n : ℂ) ^ 2 * eC (n * (u + s3)) + 1 / (n : ℂ) ^ 2 * eC (n * (u + s4))) := by
        intro n
        simp only [hc]
        have k1 : (n : ℝ) * (u + s1) = n * s1 + (n : ℝ) / 2 * x := by rw [hu]; ring
        have k2 : (n : ℝ) * (u + s2) = n * s2 + (n : ℝ) / 2 * x := by rw [hu]; ring
        have k3 : (n : ℝ) * (u + s3) = n * s3 + (n : ℝ) / 2 * x := by rw [hu]; ring
        have k4 : (n : ℝ) * (u + s4) = n * s4 + (n : ℝ) / 2 * x := by rw [hu]; ring
        rw [k1, k2, k3, k4, eC_add, eC_add, eC_add, eC_add]
        ring
      rw [show (fun n : ℤ => c n * eC ((n : ℝ) / 2 * x)) = (fun n : ℤ =>
          κ * (1 / (n : ℂ) ^ 2 * eC (n * (u + s1)) - 1 / (n : ℂ) ^ 2 * eC (n * (u + s2)) -
            1 / (n : ℂ) ^ 2 * eC (n * (u + s3)) + 1 / (n : ℂ) ^ 2 * eC (n * (u + s4)))) from
          funext hfun]
      exact HH
    · intro hr1 hr2
      set r := Int.fract x with hr
      have hx : x = (⌊x⌋ : ℝ) + r := (Int.floor_add_fract x).symm
      have hval : κ * (2 * (Real.pi : ℂ) ^ 2 * (P (u + s1) : ℂ) - 2 * (Real.pi : ℂ) ^ 2 * (P (u + s2) : ℂ) -
          2 * (Real.pi : ℂ) ^ 2 * (P (u + s3) : ℂ) + 2 * (Real.pi : ℂ) ^ 2 * (P (u + s4) : ℂ)) =
          ((-(1 / Δ) * (P (u + s1) - P (u + s2) - P (u + s3) + P (u + s4)) : ℝ) : ℂ) := by
        rw [hκ]
        push_cast
        field_simp
      rw [hval]
      rcases Int.even_or_odd' ⌊x⌋ with ⟨m, hm | hm⟩
      · -- even floor: value `+1`
        have hu' : u = (m : ℝ) + r / 2 := by rw [hu, hx, hm]; push_cast; ring
        have p1 : P (u + s1) = bb ((r + Δ) / 2) := by
          rw [show u + s1 = (m : ℝ) + (r + Δ) / 2 by rw [hu', hs1]; ring]
          exact P_int_add m (by linarith) (by linarith)
        have p2 : P (u + s2) = bb ((r - Δ) / 2) := by
          rw [show u + s2 = (m : ℝ) + (r - Δ) / 2 by rw [hu', hs2]; ring]
          exact P_int_add m (by linarith) (by linarith)
        have p3 : P (u + s3) = bb ((r + Δ + 1) / 2) := by
          rw [show u + s3 = ((m - 1 : ℤ) : ℝ) + (r + Δ + 1) / 2 by rw [hu', hs3]; push_cast; ring]
          exact P_int_add (m - 1) (by linarith) (by linarith)
        have p4 : P (u + s4) = bb ((r - Δ + 1) / 2) := by
          rw [show u + s4 = ((m - 1 : ℤ) : ℝ) + (r - Δ + 1) / 2 by rw [hu', hs4]; push_cast; ring]
          exact P_int_add (m - 1) (by linarith) (by linarith)
        have hev : Even ⌊x⌋ := ⟨m, by rw [hm]; ring⟩
        have hΔ0 : Δ ≠ 0 := hΔ.ne'
        have key : -(1 / Δ) * (bb ((r + Δ) / 2) - bb ((r - Δ) / 2) - bb ((r + Δ + 1) / 2) +
            bb ((r - Δ + 1) / 2)) = 1 := by
          unfold bb; field_simp; ring
        rw [hev.neg_one_zpow, p1, p2, p3, p4, key]
        simp
      · -- odd floor: value `-1`
        have hu' : u = (m : ℝ) + (1 + r) / 2 := by rw [hu, hx, hm]; push_cast; ring
        have p1 : P (u + s1) = bb ((1 + r + Δ) / 2) := by
          rw [show u + s1 = (m : ℝ) + (1 + r + Δ) / 2 by rw [hu', hs1]; ring]
          exact P_int_add m (by linarith) (by linarith)
        have p2 : P (u + s2) = bb ((1 + r - Δ) / 2) := by
          rw [show u + s2 = (m : ℝ) + (1 + r - Δ) / 2 by rw [hu', hs2]; ring]
          exact P_int_add m (by linarith) (by linarith)
        have p3 : P (u + s3) = bb ((r + Δ) / 2) := by
          rw [show u + s3 = (m : ℝ) + (r + Δ) / 2 by rw [hu', hs3]; ring]
          exact P_int_add m (by linarith) (by linarith)
        have p4 : P (u + s4) = bb ((r - Δ) / 2) := by
          rw [show u + s4 = (m : ℝ) + (r - Δ) / 2 by rw [hu', hs4]; ring]
          exact P_int_add m (by linarith) (by linarith)
        have hodd : Odd ⌊x⌋ := ⟨m, hm⟩
        have hΔ0 : Δ ≠ 0 := hΔ.ne'
        have key : -(1 / Δ) * (bb ((1 + r + Δ) / 2) - bb ((1 + r - Δ) / 2) - bb ((r + Δ) / 2) +
            bb ((r - Δ) / 2)) = -1 := by
          unfold bb; field_simp; ring
        rw [hodd.neg_one_zpow, p1, p2, p3, p4, key]
        simp

end

end Sol_LL_SquareWave1124_series

open LL_SquareWave1124 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      ∃ c : ℤ → ℂ, (∀ h : ℤ, ‖c h‖ ≤ C * sqW Δ h) ∧
        ∀ x : ℝ, ∃ T : ℂ,
          (Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ → T = (-1 : ℂ) ^ ⌊x⌋) ∧
          HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) T := Sol_LL_SquareWave1124_series.leaf_smoothed_square_wave_series
