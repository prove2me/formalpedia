-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_scale_lagrangian_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:43:13.90952+00:00
-- url     : https://prove2.me/submissions/2a60c404-748e-4280-94be-bb6d290dbefe

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + η k * w j * (obs k j - B j)))) :
    (∀ k, Φ xstar ≤ Φ (xs (lam k)) + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
      Inst.totalExt (Inst.constExt g) j xstar)) ∧
    ∀ n : ℕ, 0 < n →
      let A : ℝ := ∑ k ∈ Finset.range n, η k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, η k * xs (lam k) ip) / A
      A * (Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
        Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar) ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j) / 2 +
          (∑ k ∈ Finset.range n, η k ^ 2 * ∑ j, w j * (obs k j - B j) ^ 2) / 2 +
          ∑ k ∈ Finset.range n, η k * ∑ j, (lam k j - ls j) *
            (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by
  have hlh : ∀ j, lo j ≤ hi j := fun j => (h0 j).1.trans (h0 j).2
  have hbox : ∀ k j, lo j ≤ lam k j ∧ lam k j ≤ hi j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact ⟨le_min (hlh j) (le_max_left _ _), min_le_left _ _⟩
  have hnn : ∀ k j, 0 ≤ lam k j := fun k j => (hlo j).trans (hbox k j).1
  have hls : ∀ j, 0 ≤ ls j := fun j => (hlo j).trans (hlsb j).1
  obtain ⟨-, hsup, -⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g
  obtain ⟨G, hG⟩ : ∃ G : ℕ → J → ℝ, ∀ k j, G k j = Inst.totalExt (Inst.constExt g) j (xs (lam k)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Gs, hGs⟩ : ∃ Gs : J → ℝ, ∀ j, Gs j = Inst.totalExt (Inst.constExt g) j xstar :=
    ⟨_, fun _ => rfl⟩
  have hv := hsup ls hls xstar hxstar
  -- per-round Lagrangian excess L_k = Φ(x^k) + ⟨λ*, G^k - G*⟩ - Φ(x*)
  -- lower bound: L_k ≥ 0 (supergradient at λ^k, evaluated at λ*)
  have hL0 : ∀ k, 0 ≤ Φ (xs (lam k)) + ∑ j, ls j * (G k j - Gs j) - Φ xstar := by
    intro k
    have hvk := hsup (lam k) (hnn k) (xs (lam k)) (hxs _ (hnn k))
    have h := hvk.2 ls
    rw [hv.1, hvk.1] at h
    simp only [← hG, ← hGs] at h
    have e : ∑ j, lam k j * G k j + ∑ j, (ls j - lam k j) * G k j - ∑ j, ls j * Gs j =
        ∑ j, ls j * (G k j - Gs j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- upper bound: L_k ≤ ⟨λ^k - λ*, B - G^k⟩ (supergradient at λ*, evaluated at λ^k)
  have hLk : ∀ k, Φ (xs (lam k)) + ∑ j, ls j * (G k j - Gs j) - Φ xstar ≤
      ∑ j, (lam k j - ls j) * (B j - G k j) := by
    intro k
    have hvk := (hsup (lam k) (hnn k) (xs (lam k)) (hxs _ (hnn k))).1
    have h := hv.2 (lam k)
    rw [hv.1, hvk] at h
    simp only [← hG, ← hGs] at h
    have e : ∑ j, ls j * Gs j + ∑ j, (lam k j - ls j) * Gs j - ∑ j, lam k j * G k j +
        ∑ j, ls j * (G k j - Gs j) =
        ∑ j, (lam k j - ls j) * (B j - G k j) + ∑ j, (lam k j - ls j) * (Gs j - B j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsign : ∑ j, (lam k j - ls j) * (Gs j - B j) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      rw [hGs]
      rcases lt_trichotomy (lam k j) (ls j) with hlt | heq | hgt
      · have := hup j (lt_of_le_of_lt (hbox k j).1 hlt)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · rw [heq, sub_self, zero_mul]
      · have := hdown j (lt_of_lt_of_le hgt (hbox k j).2)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  -- nonexpansiveness of the projection towards λ*
  have hcoord : ∀ k j, 2 * η k * ((lam k j - ls j) * (B j - G k j)) ≤
      ((lam k j - ls j) ^ 2 / w j - (lam (k + 1) j - ls j) ^ 2 / w j) +
        η k ^ 2 * (w j * (obs k j - B j) ^ 2) + 2 * η k * ((lam k j - ls j) * (obs k j - G k j)) := by
    intro k j
    have key : ∀ u t : ℝ, lo j ≤ t → t ≤ hi j → (min (hi j) (max (lo j) u) - t) ^ 2 ≤ (u - t) ^ 2 := by
      intro u t ht1 ht2
      rcases le_total u (lo j) with h1 | h1
      · rw [max_eq_left h1, min_eq_right (hlh j)]; nlinarith
      · rw [max_eq_right h1]
        rcases le_total u (hi j) with h2 | h2
        · rw [min_eq_right h2]
        · rw [min_eq_left h2]; nlinarith
    have hsq : (lam (k + 1) j - ls j) ^ 2 ≤ (lam k j + η k * w j * (obs k j - B j) - ls j) ^ 2 := by
      rw [hstep k j]
      exact key _ _ (hlsb j).1 (hlsb j).2
    have hwj := hw j
    have e : ((lam k j - ls j) ^ 2 / w j - (lam (k + 1) j - ls j) ^ 2 / w j) +
        η k ^ 2 * (w j * (obs k j - B j) ^ 2) + 2 * η k * ((lam k j - ls j) * (obs k j - G k j)) =
        ((lam k j - ls j) ^ 2 - (lam (k + 1) j - ls j) ^ 2 + η k ^ 2 * w j ^ 2 * (obs k j - B j) ^ 2 +
          2 * η k * ((lam k j - ls j) * (obs k j - G k j)) * w j) / w j := by
      field_simp
    rw [e, le_div_iff₀ hwj]
    nlinarith
  -- telescoping with variable steps
  have htel : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n,
      η k * (Φ (xs (lam k)) + ∑ j, ls j * (G k j - Gs j) - Φ xstar) + ∑ j, (lam n j - ls j) ^ 2 / w j ≤
      ∑ j, (lam 0 j - ls j) ^ 2 / w j +
        ∑ k ∈ Finset.range n, η k ^ 2 * ∑ j, w j * (obs k j - B j) ^ 2 +
        2 * ∑ k ∈ Finset.range n, η k * ∑ j, (lam k j - ls j) * (obs k j - G k j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (hLk n) (by linarith [hη n] : (0 : ℝ) ≤ 2 * η n)
      have h2 : 2 * η n * ∑ j, (lam n j - ls j) * (B j - G n j) ≤
          ∑ j, (lam n j - ls j) ^ 2 / w j - ∑ j, (lam (n + 1) j - ls j) ^ 2 / w j +
            η n ^ 2 * ∑ j, w j * (obs n j - B j) ^ 2 +
            2 * η n * ∑ j, (lam n j - ls j) * (obs n j - G n j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => hcoord n j
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have e3 : 2 * η n * ∑ j, (lam n j - ls j) * (obs n j - G n j) =
          2 * (η n * ∑ j, (lam n j - ls j) * (obs n j - G n j)) := by ring
      nlinarith
  refine ⟨fun k => ?_, ?_⟩
  · have := hL0 k
    simp only [hG, hGs] at this
    linarith
  intro n hn A xbar
  have hApos : 0 < A := Finset.sum_pos (fun k _ => hη k) ⟨0, Finset.mem_range.2 hn⟩
  have hA' : A ≠ 0 := hApos.ne'
  have hfeas : ∀ k, xs (lam k) ∈ N.feasible := fun k => (hxs _ (hnn k)).1
  -- Jensen with weights η_k / A
  have hjensen : Φ xbar ≤ ∑ k ∈ Finset.range n, (η k / A) * Φ (xs (lam k)) := by
    have hx : xbar = ∑ k ∈ Finset.range n, (η k / A) • xs (lam k) := by
      funext ip
      simp only [xbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hx]
    have := hΦ.2.map_sum_le (t := Finset.range n) (w := fun k => η k / A)
      (p := fun k => xs (lam k)) (fun k _ => div_nonneg (hη k).le hApos.le)
      (by rw [← Finset.sum_div]; exact div_self hA')
      (fun k _ => fun ip => (hfeas k).1 ip)
    simpa only [smul_eq_mul] using this
  -- linearity of the emissions
  have hGbar : ∀ j, Inst.totalExt (Inst.constExt g) j xbar =
      (∑ k ∈ Finset.range n, η k * G k j) / A := by
    intro j
    simp only [hG, xbar, Inst.totalExt, Inst.constExt]
    simp only [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ip _ => ?_
    ring
  have hsumL : A * (Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar - Gs j) -
      Φ xstar) ≤
      ∑ k ∈ Finset.range n, η k * (Φ (xs (lam k)) + ∑ j, ls j * (G k j - Gs j) - Φ xstar) := by
    simp only [hGbar]
    have ephi : A * ∑ k ∈ Finset.range n, η k / A * Φ (xs (lam k)) =
        ∑ k ∈ Finset.range n, η k * Φ (xs (lam k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by field_simp
    have elin : A * ∑ j, ls j * ((∑ k ∈ Finset.range n, η k * G k j) / A - Gs j) =
        ∑ k ∈ Finset.range n, η k * ∑ j, ls j * (G k j - Gs j) := by
      have e1 : ∀ j, A * (ls j * ((∑ k ∈ Finset.range n, η k * G k j) / A - Gs j)) =
          ∑ k ∈ Finset.range n, η k * (ls j * (G k j - Gs j)) := by
        intro j
        have e2 : ∑ k ∈ Finset.range n, η k * (ls j * (G k j - Gs j)) =
            ls j * (∑ k ∈ Finset.range n, η k * G k j) - ls j * Gs j * A := by
          simp only [A, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [e2]
        field_simp
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    have esum : ∑ k ∈ Finset.range n, η k * (Φ (xs (lam k)) + ∑ j, ls j * (G k j - Gs j) - Φ xstar) =
        ∑ k ∈ Finset.range n, η k * Φ (xs (lam k)) +
          ∑ k ∈ Finset.range n, η k * ∑ j, ls j * (G k j - Gs j) - A * Φ xstar := by
      simp only [A, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [esum]
    have hj := mul_le_mul_of_nonneg_left hjensen hApos.le
    have e3 : A * (Φ xbar + ∑ j, ls j * ((∑ k ∈ Finset.range n, η k * G k j) / A - Gs j) -
        Φ xstar) = A * Φ xbar + A * ∑ j, ls j * ((∑ k ∈ Finset.range n, η k * G k j) / A - Gs j) -
          A * Φ xstar := by ring
    rw [e3]
    linarith
  have hT := htel n
  have hDn : 0 ≤ ∑ j, (lam n j - ls j) ^ 2 / w j :=
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  simp only [hG] at hT hsumL
  simp only [← hGs]
  linarith
