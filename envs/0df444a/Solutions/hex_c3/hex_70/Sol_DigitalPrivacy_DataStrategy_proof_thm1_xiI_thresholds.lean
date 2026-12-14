-- Prove2me | solution 1 for DigitalPrivacy.DataStrategy.proof_thm1_xiI_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:59.041329+00:00
-- url     : https://prove2.me/submissions/40f761ef-09a9-4b23-a10a-5932fd1b3562

import Mathlib
import Definitions.hex_43.hex_fb.Def_DigitalPrivacy_DataStrategy_cInv
import Definitions.hex_14.hex_14.Def_DigitalPrivacy_DataStrategy_cH
import Definitions.hex_15.hex_e8.Def_DigitalPrivacy_DataStrategy_xiI
import Definitions.hex_30.hex_c5.Def_DigitalPrivacy_DataStrategy_psiL
import Definitions.hex_e4.hex_ee.Def_DigitalPrivacy_DataStrategy_psiH

open DigitalPrivacy.DataStrategy

private lemma cost_sq {c x N A B ψ : ℝ} (hc : c ≠ 0) (hx : 0 < x)
    (hA : 0 < A) (hB : 0 < B) (hψ : 0 < ψ) (hN : N + x * A = 2 * B) :
    c * (x * N / A) = c * (-x ^ 2 + x * Real.sqrt (1 / ψ * B)) ↔
      A ^ 2 = 4 * ψ * B := by
  rw [mul_right_inj' hc, mul_div_assoc,
    show -x ^ 2 + x * Real.sqrt (1 / ψ * B) = x * (Real.sqrt (1 / ψ * B) - x) by ring,
    mul_right_inj' hx.ne', eq_sub_iff_add_eq, div_add' _ _ _ hA.ne', hN, eq_comm,
    Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity : 0 < 2 * B / A),
    ← pow_two (2 * B / A), div_pow, one_div_mul_eq_div, eq_comm,
    div_eq_div_iff hψ.ne' (pow_ne_zero 2 hA.ne'),
    show (2 * B) ^ 2 * ψ = B * (4 * ψ * B) by ring, mul_right_inj' hB.ne']

private lemma square_criterion {A B K ψ D : ℝ} (hK : 0 < K) (hψ : K < ψ)
    (hA : 0 < A) (hid : A ^ 2 - 4 * K * B = D ^ 2) :
    A ^ 2 = 4 * ψ * B ↔ A = |D| * Real.sqrt (ψ / (ψ - K)) := by
  have hd := sub_pos.mpr hψ
  have hr := div_pos (hK.trans hψ) hd
  rw [← sq_eq_sq₀ hA.le (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
    mul_pow, sq_abs, Real.sq_sqrt hr.le, ← hid, ← mul_div_assoc, eq_div_iff hd.ne']
  constructor
  · intro h
    linear_combination -K * h
  · intro h
    apply mul_left_cancel₀ hK.ne'
    linear_combination -h

-- This equivalence also holds at zero, where cancelling ξ in the cost equation would fail.
private lemma xi_sq {ρ P ψ ξ : ℝ} (hPρ : 0 < P * ρ) (hψ : P * ρ < ψ)
    (hA : 0 < P + (1 - P) * ρ + 2 * ξ * P * ρ) :
    (P + (1 - P) * ρ + 2 * ξ * P * ρ) ^ 2 =
      4 * ψ * ((1 + ρ * ξ) * (1 - P + P * ξ)) ↔ ξ = xiI ρ P ψ := by
  have hden : 0 < 2 * P * ρ := by rw [mul_assoc]; positivity
  rw [square_criterion (D := P - (1 - P) * ρ) hPρ hψ hA (by ring), xiI, if_pos hPρ,
    one_div_mul_eq_div, eq_div_iff hden.ne']
  constructor <;> intro h <;> linear_combination h

private lemma gap_order {x y z w k : ℝ} (hk : 0 < k) (h : y - x = k * (z - w) ^ 2) :
    x ≤ y ∧ (x = y ↔ z = w) := by
  constructor
  · rw [← sub_nonneg, h]
    positivity
  · rw [eq_comm, ← sub_eq_zero, h, mul_eq_zero_iff_left hk.ne', sq_eq_zero_iff, sub_eq_zero]

theorem solution {β ρ P : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hPρ : 0 < P * ρ) :
    (∀ ψ : ℝ, P * ρ < ψ → ∀ ξ : ℝ, 0 < ξ →
      (cInv β ρ P ξ = cH β ρ P ψ ξ ↔ ξ = xiI ρ P ψ)) ∧
    P * ρ ≤ psiL ρ P ∧ (P * ρ = psiL ρ P ↔ P * (1 + ρ) = ρ) ∧
    (P < 1 → psiL ρ P ≤ psiH ρ P ∧ (psiL ρ P = psiH ρ P ↔ P * (1 + ρ) = ρ)) ∧
    (P * (1 + ρ) ≠ ρ →
      xiI ρ P (psiL ρ P) = 1 ∧ StrictAntiOn (xiI ρ P) (Set.Ioi (P * ρ)) ∧
      (P < 1 → xiI ρ P (psiH ρ P) = 0)) := by
  have hP : 0 < P := pos_of_mul_pos_left hPρ hρ0
  have h1P := sub_nonneg.mpr hP1
  have hA (ξ : ℝ) (hξ : 0 ≤ ξ) : 0 < P + (1 - P) * ρ + 2 * ξ * P * ρ := by
    positivity
  have hL : P * ρ ≤ psiL ρ P ∧ (P * ρ = psiL ρ P ↔ P * (1 + ρ) = ρ) := by
    apply gap_order (k := 1 / (4 * (1 + ρ))) (by positivity)
    unfold psiL
    field_simp
    ring
  have hH (hp : P < 1) :
      psiL ρ P ≤ psiH ρ P ∧ (psiL ρ P = psiH ρ P ↔ P * (1 + ρ) = ρ) := by
    have hp' := sub_pos.mpr hp
    apply gap_order (k := (P + ρ) / (4 * (1 - P) * (1 + ρ))) (by positivity)
    unfold psiL psiH
    field_simp
    ring
  refine ⟨?_, hL.1, hL.2, hH, ?_⟩
  · intro ψ hψ ξ hξ
    rw [cInv, cH, mul_assoc (1 / ψ)]
    refine Iff.trans ?_ (xi_sq hPρ hψ (hA ξ hξ.le))
    have hb := sub_pos.mpr hβ1
    exact cost_sq (by positivity) hξ (hA ξ hξ.le) (by positivity) (hPρ.trans hψ) (by ring)
  · intro hne
    have hl := lt_of_le_of_ne hL.1 (mt hL.2.mp hne)
    refine ⟨?_, ?_, ?_⟩
    · symm
      apply (xi_sq hPρ hl (hA 1 zero_le_one)).mp
      unfold psiL
      field_simp
      ring
    · intro ψ hψ φ hφ hlt
      change P * ρ < ψ at hψ
      change P * ρ < φ at hφ
      have hrat : φ / (φ - P * ρ) < ψ / (ψ - P * ρ) := by
        rw [div_lt_div_iff₀ (sub_pos.mpr hφ) (sub_pos.mpr hψ)]
        linear_combination (P * ρ) * hlt
      have hs := Real.sqrt_lt_sqrt (div_pos (hPρ.trans hφ) (sub_pos.mpr hφ)).le hrat
      have hd : 0 < |P - (1 - P) * ρ| := by
        apply abs_pos.mpr
        intro h
        apply hne
        linear_combination h
      simp only [xiI, if_pos hPρ]
      exact mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl
        (mul_lt_mul_of_pos_left hs hd)) (by rw [mul_assoc]; positivity)
    · intro hp
      have hp' := sub_pos.mpr hp
      symm
      apply (xi_sq hPρ (hl.trans_le (hH hp).1) (hA 0 le_rfl)).mp
      unfold psiH
      field_simp
      ring
