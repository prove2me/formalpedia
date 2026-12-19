-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_cocoercive_extended_step_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:45:36.946132+00:00
-- url     : https://prove2.me/submissions/977796a6-6c2a-4432-bc1f-6ee3c6ec3682

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α)
    (hακ : α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
      (1 - α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  set Cw := ∑ j, w j * ∑ ip, g j ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  -- the equilibrium price is a fixed point of the projected update
  have hfix : ∀ j, ls j = min (hi j) (max (lo j) (ls j + α * w j * (Gt j xstar - B j))) := by
    intro j
    have hαw : 0 ≤ α * w j := mul_nonneg hα.le (hw j).le
    obtain ⟨h1, h2⟩ := hlsb j
    rcases eq_or_lt_of_le h1 with hl | hl
    · rcases eq_or_lt_of_le h2 with hh | hh
      · have : max (lo j) (ls j + α * w j * (Gt j xstar - B j)) ≥ hi j := by
          rw [← hh, ← hl]; exact le_max_left _ _
        rw [min_eq_left this, hh]
      · have hd := hdown j hh
        have : ls j + α * w j * (Gt j xstar - B j) ≤ lo j := by
          have : α * w j * (Gt j xstar - B j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hαw (by simp only [hGt]; linarith)
          linarith
        rw [max_eq_left this, min_eq_right (hlohi j), hl]
    · have hu := hup j hl
      rcases eq_or_lt_of_le h2 with hh | hh
      · have : hi j ≤ ls j + α * w j * (Gt j xstar - B j) := by
          have : 0 ≤ α * w j * (Gt j xstar - B j) :=
            mul_nonneg hαw (by simp only [hGt]; linarith)
          linarith
        rw [max_eq_right (by linarith), min_eq_left this, hh]
      · have hd := hdown j hh
        have hz : Gt j xstar - B j = 0 := by simp only [hGt]; linarith
        rw [hz, mul_zero, add_zero, max_eq_right h1, min_eq_right h2]
  set t := 2 - α * Cw / μ with ht
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg, div_le_iff₀ hμ]; linarith
  -- one step contraction
  have hone : ∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j ≤
      (1 - α * κ * t) * ∑ j, (lam k j - ls j) ^ 2 / w j := by
    intro k
    set l := lam k with hl
    set dG : J → ℝ := fun j => Gt j (xs l) - Gt j xstar with hdG
    set D := ∑ j, (l j - ls j) ^ 2 / w j with hD
    set P := -∑ j, (l j - ls j) * dG j with hP
    set Q := ∑ j, w j * dG j ^ 2 with hQ
    set E := ∑ ip, (xs l ip - xstar ip) ^ 2 with hE
    have hxl := hxs l (hnn k)
    -- strong monotonicity of the routing response (Lemma 4.1)
    have hPE : μ * E ≤ P :=
      (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl).1
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP0 : 0 ≤ P := le_trans (mul_nonneg hμ.le hE0) hPE
    -- weighted Cauchy–Schwarz: Q ≤ Cw E
    have hQE : Q ≤ Cw * E := by
      have hj : ∀ j, dG j ^ 2 ≤ (∑ ip, g j ip ^ 2) * E := by
        intro j
        have hd : dG j = ∑ ip, g j ip * (xs l ip - xstar ip) := by
          simp only [hdG, hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
        rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      calc Q ≤ ∑ j, w j * ((∑ ip, g j ip ^ 2) * E) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (hw j).le
        _ = Cw * E := by rw [hCw, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    -- weighted co-coercivity: μ Q ≤ Cw P
    have hcoc : μ * Q ≤ Cw * P := by
      have h1 : μ * Q ≤ μ * (Cw * E) := mul_le_mul_of_nonneg_left hQE hμ.le
      have h2 : Cw * (μ * E) ≤ Cw * P := mul_le_mul_of_nonneg_left hPE hCw0
      nlinarith
    -- strong response: κ D ≤ P
    have hκP : κ * D ≤ P := by
      have := hκ l (hnn k)
      linarith
    -- projection is nonexpansive
    have hproj : ∀ j, (lam (k + 1) j - ls j) ^ 2 / w j ≤ ((l j - ls j) + α * w j * dG j) ^ 2 / w j := by
      intro j
      apply div_le_div_of_nonneg_right _ (hw j).le
      rw [hstep k j]
      conv_lhs => rw [hfix j]
      have h := hclamp j (l j + α * w j * (Gt j (xs l) - B j)) (ls j + α * w j * (Gt j xstar - B j))
      have heq : l j + α * w j * (Gt j (xs l) - B j) - (ls j + α * w j * (Gt j xstar - B j)) =
          (l j - ls j) + α * w j * dG j := by
        simp only [hdG]; ring
      rw [heq] at h
      rw [← sq_abs, ← sq_abs ((l j - ls j) + α * w j * dG j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hexp : ∑ j, ((l j - ls j) + α * w j * dG j) ^ 2 / w j = D - 2 * α * P + α ^ 2 * Q := by
      have hterm : ∀ j, ((l j - ls j) + α * w j * dG j) ^ 2 / w j =
          (l j - ls j) ^ 2 / w j + 2 * α * ((l j - ls j) * dG j) + α ^ 2 * (w j * dG j ^ 2) := by
        intro j
        have := (hw j).ne'
        field_simp
        ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [hD, hP, hQ]
      ring
    have hsum : ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j ≤ D - 2 * α * P + α ^ 2 * Q := by
      rw [← hexp]
      exact Finset.sum_le_sum fun j _ => hproj j
    have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (Cw * P) := by
      have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
      linarith
    have h4 : α ^ 2 * Q ≤ α ^ 2 * Cw * P / μ := by
      rw [le_div_iff₀ hμ]; linarith
    have hid : α ^ 2 * Cw * P / μ = 2 * α * P - α * t * P := by
      rw [ht]; field_simp; ring
    have hαt : 0 ≤ α * t := mul_nonneg hα.le ht0
    have h5 : α * t * (κ * D) ≤ α * t * P := mul_le_mul_of_nonneg_left hκP hαt
    nlinarith
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have hρ : 0 ≤ 1 - α * κ * t := by linarith
    calc ∑ j, (lam (m + 1) j - ls j) ^ 2 / w j ≤ (1 - α * κ * t) * ∑ j, (lam m j - ls j) ^ 2 / w j := hone m
      _ ≤ (1 - α * κ * t) * ((1 - α * κ * t) ^ m * ∑ j, (lam 0 j - ls j) ^ 2 / w j) :=
          mul_le_mul_of_nonneg_left ih hρ
      _ = (1 - α * κ * t) ^ (m + 1) * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by ring
