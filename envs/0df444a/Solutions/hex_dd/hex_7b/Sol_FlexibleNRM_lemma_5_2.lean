-- Prove2me | solution 1 for FlexibleNRM.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:09:09.383915+00:00
-- url     : https://prove2.me/submissions/08561f79-3eae-428e-9d8b-e445746ff150

import Mathlib
import Definitions.hex_08.hex_0c.Def_FlexibleNRM_Substitutable
import Definitions.hex_3d.hex_ba.Def_FlexibleNRM_IsCalibration
import Definitions.hex_f5.hex_71.Def_FlexibleNRM_vfaResource

open FlexibleNRM

/-- An assortment maximizing `∑ φ_jt(S) b_j` has `φ_jt(S) b_j ≥ 0` for every `j`. -/
theorem flexNRM_term_nonneg {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 N.T) (b : Fin n → ℝ) (S : Finset (Fin n))
    (hS : ∀ Q : Finset (Fin n), ∑ j, (N.φ t).prob Q j * b j ≤ ∑ j, (N.φ t).prob S j * b j)
    (j : Fin n) : 0 ≤ (N.φ t).prob S j * b j := by
  set S' := S.filter fun k => 0 < b k with hS'
  have h1 : ∀ k, (N.φ t).prob S k * max (b k) 0 ≤ (N.φ t).prob S' k * b k := by
    intro k
    by_cases hb : 0 < b k
    · rw [max_eq_left hb.le]
      by_cases hk : k ∈ S
      · have hkS' : k ∈ S' := Finset.mem_filter.mpr ⟨hk, hb⟩
        exact mul_le_mul_of_nonneg_right
          (hsub t ht S' S (Finset.filter_subset _ _) k hkS') hb.le
      · have hkS' : k ∉ S' := fun h => hk (Finset.mem_filter.mp h).1
        rw [(N.φ t).prob_eq_zero_of_not_mem S k hk,
          (N.φ t).prob_eq_zero_of_not_mem S' k hkS']
    · have hkS' : k ∉ S' := fun h => hb (Finset.mem_filter.mp h).2
      rw [max_eq_right (not_lt.mp hb), (N.φ t).prob_eq_zero_of_not_mem S' k hkS']
      simp
  have hsum : ∑ k, (N.φ t).prob S k * (max (b k) 0 - b k) ≤ 0 := by
    have := (Finset.sum_le_sum fun k _ => h1 k).trans (hS S')
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (N.φ t).prob S k * (max (b k) 0 - b k) := fun k _ =>
    mul_nonneg ((N.φ t).prob_nonneg S k) (sub_nonneg.mpr (le_max_left _ _))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hsum (Finset.sum_nonneg hnn)) j (Finset.mem_univ j)
  have : (N.φ t).prob S j * b j = (N.φ t).prob S j * max (b j) 0 := by
    rw [mul_sub] at hz; linarith
  rw [this]
  exact mul_nonneg ((N.φ t).prob_nonneg S j) (le_max_right _ _)

theorem flexNRM_gamma_antitone {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    {θ : ℝ} (hθ : 1 ≤ θ) {γ : Fin n → Fin r → ℕ → ℝ} {phat : Fin n → ℕ → Fin r}
    {Shat : ℕ → Finset (Fin n)} (hcal : IsCalibration N θ γ phat Shat)
    (j : Fin n) (p : Fin r) (hp : p ∈ N.R j) :
    (∀ t ∈ Finset.Icc 1 N.T, γ j p (t + 1) ≤ γ j p t) ∧ γ j p (N.T + 1) = 0 ∧
      ∀ t ∈ Finset.Icc 1 (N.T + 1), 0 ≤ γ j p t := by
  have hstep : ∀ t ∈ Finset.Icc 1 N.T, γ j p (t + 1) ≤ γ j p t := by
    intro t ht
    rw [hcal.gamma_step t ht j p hp]
    have key := flexNRM_term_nonneg N hsub t ht (fun k => netRevenue N θ γ k (phat k t) t)
      (Shat t) (hcal.Shat_max t ht) j
    split_ifs with h
    · subst h; simp only [mul_one] at *; linarith
    · simp
  refine ⟨hstep, hcal.boundary j p hp, ?_⟩
  have hk : ∀ k, k ≤ N.T → 0 ≤ γ j p (N.T + 1 - k) := by
    intro k
    induction k with
    | zero => intro _; simp [hcal.boundary j p hp]
    | succ k ih =>
      intro hk
      have h := hstep (N.T + 1 - (k + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have he : N.T + 1 - (k + 1) + 1 = N.T + 1 - k := by omega
      rw [he] at h
      exact (ih (by omega)).trans h
  intro t ht
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
  have := hk (N.T + 1 - t) (by omega)
  rwa [show N.T + 1 - (N.T + 1 - t) = t by omega] at this

/-- Removing one unit of each resource of route `p` lowers `ψ_q` by at most `∑_{i ∈ A_p} a_iq / c_i`. -/
theorem flexNRM_psi_drop {n m r : ℕ} (N : Network n m r) (p q : Fin r) (w : Fin m → ℤ) :
    psi N q w - psi N q (w - ∑ i ∈ N.A p, Pi.single i 1) ≤
      ∑ i ∈ N.A p, (1 / (N.c i : ℝ)) * (N.a i q : ℝ) := by
  set w' : Fin m → ℤ := w - ∑ i ∈ N.A p, Pi.single i 1 with hw'def
  obtain ⟨i0, hi0, he⟩ := Finset.exists_mem_eq_inf' (N.A_nonempty q)
    (fun i => ((w' i : ℤ) : ℝ) / (N.c i : ℝ))
  have hle : psi N q w ≤ (w i0 : ℝ) / (N.c i0 : ℝ) := Finset.inf'_le _ hi0
  have hw' : w' i0 = w i0 - if i0 ∈ N.A p then 1 else 0 := by
    simp [hw'def, Finset.sum_apply, Pi.single_apply]
  have hc : (0 : ℝ) < N.c i0 := by exact_mod_cast N.c_pos i0
  have hnn : ∀ i ∈ N.A p, (0 : ℝ) ≤ (1 / (N.c i : ℝ)) * (N.a i q : ℝ) := fun i _ => by positivity
  have h2 : psi N q w' = ((w' i0 : ℤ) : ℝ) / (N.c i0 : ℝ) := he
  rw [h2, hw']
  by_cases hp : i0 ∈ N.A p
  · have hs := Finset.single_le_sum hnn hp
    have ha : (N.a i0 q : ℝ) = 1 := by simp [Network.a, hi0]
    rw [ha, mul_one] at hs
    rw [if_pos hp]
    push_cast
    have : (w i0 : ℝ) / N.c i0 - ((w i0 : ℝ) - 1) / N.c i0 = 1 / N.c i0 := by
      field_simp; ring
    linarith
  · rw [if_neg hp]
    have := Finset.sum_nonneg hnn
    push_cast
    rw [sub_zero]
    linarith

theorem solution {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    {θ : ℝ} (hθ : 1 ≤ θ) {γ : Fin n → Fin r → ℕ → ℝ} {phat : Fin n → ℕ → Fin r}
    {Shat : ℕ → Finset (Fin n)} (hcal : IsCalibration N θ γ phat Shat)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 (N.T + 1)) (p : Fin r) (w : Fin m → ℤ) (hw : 0 ≤ w) :
    vfaResource N γ t w - vfaResource N γ t (w - ∑ i ∈ N.A p, Pi.single i 1) ≤
      opportunityCost N γ p t := by
  have hR : opportunityCost N γ p t =
      ∑ k, ∑ q ∈ N.R k, γ k q t * ∑ i ∈ N.A p, (1 / (N.c i : ℝ)) * (N.a i q : ℝ) := by
    unfold opportunityCost
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hR]
  unfold vfaResource
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (flexNRM_psi_drop N p q w)
    ((flexNRM_gamma_antitone N hsub hθ hcal k q hq).2.2 t ht)
