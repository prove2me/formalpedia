-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_diminishing_steps_lagrangian_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:29:39.111057+00:00
-- url     : https://prove2.me/submissions/82e62fd2-1ec6-4d3d-ae99-00719869e1d3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_09.hex_94.Thm_CarbonPricingTraffic_section_7_price_corridor_variable_steps_lagrangian_gap

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (c : ℝ) (hc : 0 < c)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
          Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar ≤
        (∑ j, (lam 0 j - ls j) ^ 2 + c ^ 2 * M * (1 + Real.log n)) / (2 * c * Real.sqrt n) := by
  intro n hn A xbar
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun k : ℕ => c / Real.sqrt ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hαk : ∀ k, α k = c / Real.sqrt ((k : ℝ) + 1) := fun k => by rw [hαdef]
  have hsq1 : ∀ k : ℕ, 1 ≤ Real.sqrt ((k : ℝ) + 1) := fun k => by
    rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hα : ∀ k, 0 < α k := fun k => by
    rw [hαk]; exact div_pos hc (lt_of_lt_of_le one_pos (hsq1 k))
  have hstep' : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) := by
    intro k j; rw [hαk]; exact hstep k j
  have hlh : ∀ j, lo j ≤ hi j := fun j => (h0 j).1.trans (h0 j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    have hbox : lo j ≤ lam k j := by
      cases k with
      | zero => exact (h0 j).1
      | succ k => rw [hstep k j]; exact le_min (hlh j) (le_max_left _ _)
    exact (hlo j).trans hbox
  have hAeq : A = ∑ k ∈ Finset.range n, α k := by simp only [A, hαk]
  have hxeq : xbar = fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) /
      ∑ k ∈ Finset.range n, α k := by
    funext ip; simp only [xbar, hαk, A]
  have hgap := (section_7_price_corridor_variable_steps_lagrangian_gap N τ Φ hΦ g B xs hxs ls xstar
    hxstar lo hi hlo hlsb hup hdown α hα lam h0 hstep').2 n hn
  simp only [] at hgap
  rw [← hxeq, ← hAeq] at hgap
  -- lower bound on the accumulated step: A ≥ c √n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hAlow : c * Real.sqrt n ≤ A := by
    have hterm : ∀ k ∈ Finset.range n, c / Real.sqrt n ≤ α k := by
      intro k hk
      rw [hαk]
      have hk' : (k : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.1 hk; exact_mod_cast this
      exact div_le_div_of_nonneg_left hc.le (lt_of_lt_of_le one_pos (hsq1 k))
        (Real.sqrt_le_sqrt hk')
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hAeq] at h
    have e : (n : ℝ) * (c / Real.sqrt n) = c * Real.sqrt n := by
      rw [mul_div_assoc', div_eq_iff hsn.ne']
      rw [mul_assoc, Real.mul_self_sqrt hnpos.le]; ring
    linarith
  -- upper bound on the accumulated squared steps: ∑ α_k² ≤ c² (1 + log n)
  have hharm : ∑ k ∈ Finset.range n, α k ^ 2 ≤ c ^ 2 * (1 + Real.log n) := by
    have e : ∑ k ∈ Finset.range n, α k ^ 2 = c ^ 2 * (harmonic n : ℝ) := by
      rw [harmonic]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hαk, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (sq_nonneg c)
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hM 0 fun _ => le_rfl)
  have hS : ∑ k ∈ Finset.range n, α k ^ 2 * ∑ j,
      (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 ≤ c ^ 2 * M * (1 + Real.log n) := by
    calc ∑ k ∈ Finset.range n, α k ^ 2 * ∑ j,
          (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2
        ≤ ∑ k ∈ Finset.range n, α k ^ 2 * M :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM _ (hnn k)) (sq_nonneg _)
      _ = (∑ k ∈ Finset.range n, α k ^ 2) * M := by rw [Finset.sum_mul]
      _ ≤ c ^ 2 * (1 + Real.log n) * M := mul_le_mul_of_nonneg_right hharm hM0
      _ = c ^ 2 * M * (1 + Real.log n) := by ring
  have hlog : 0 ≤ 1 + Real.log n := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn); linarith
  have hR0 : 0 ≤ ∑ j, (lam 0 j - ls j) ^ 2 + c ^ 2 * M * (1 + Real.log n) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (lam 0 j - ls j)
    have : 0 ≤ c ^ 2 * M * (1 + Real.log n) := mul_nonneg (mul_nonneg (sq_nonneg c) hM0) hlog
    linarith
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
      Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar := ⟨_, rfl⟩
  rw [← hLg] at hgap ⊢
  have h1 : A * Lg ≤ (∑ j, (lam 0 j - ls j) ^ 2 + c ^ 2 * M * (1 + Real.log n)) / 2 := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt Lg 0 with hneg | hpos
  · have := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity : (0 : ℝ) ≤ 2 * c * Real.sqrt n)
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hAlow hpos.le
    have e : Lg * (2 * c * Real.sqrt n) = 2 * (Lg * (c * Real.sqrt n)) := by ring
    have e2 : Lg * A = A * Lg := by ring
    linarith
