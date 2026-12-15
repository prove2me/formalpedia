-- Prove2me | solution 1 for FlexibleNRM.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:54:26.274153+00:00
-- url     : https://prove2.me/submissions/aa1c7e5d-27df-48bb-b1b4-9400c61f7b05

import Mathlib
import Definitions.hex_08.hex_0c.Def_FlexibleNRM_Substitutable
import Definitions.hex_35.hex_49.Def_FlexibleNRM_maxResources
import Definitions.hex_3d.hex_ba.Def_FlexibleNRM_IsCalibration
import Definitions.hex_09.hex_b7.Def_FlexibleNRM_zLP
import Definitions.hex_c4.hex_02.Def_FlexibleNRM_dualObjective

namespace FlexibleNRM

section Aux
variable {n m r : ℕ}

lemma lp_nonempty (N : Network n m r) : (lpValues N).Nonempty := by
  classical
  refine ⟨lpObjective N (fun _ S => if S = ∅ then 1 else 0),
    fun _ S => if S = ∅ then 1 else 0, fun _ _ => 0, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro j
    simp [(N.φ _).prob_eq_zero_of_not_mem ∅ j (by simp)]
  · intro i; simp
  · intro t _; simp
  · intro t _ S; split_ifs <;> norm_num
  · intro j p _; exact le_refl _

lemma weak_dual (N : Network n m r) (μ : Fin m → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    zLP N ≤ dualObjective N μ := by
  classical
  apply csSup_le (lp_nonempty N)
  rintro v ⟨h, y, hf, rfl⟩
  set M : Fin n → ℝ := fun j => (N.R j).sup' (N.R_nonempty j)
    (fun p => N.f j - ∑ i, (N.a i p : ℝ) * μ i) with hM
  set D : ℕ → ℝ := fun t => Finset.univ.sup' Finset.univ_nonempty
    (fun S : Finset (Fin n) => ∑ j, (N.φ t).prob S j * M j) with hD
  have hdual : dualObjective N μ = ∑ t ∈ Finset.Icc 1 N.T, D t + ∑ i, (N.c i : ℝ) * μ i := rfl
  have e1 : lpObjective N h = ∑ j, N.f j * ∑ p ∈ N.R j, y j p := by
    unfold lpObjective
    have : ∀ j, ∑ p ∈ N.R j, y j p
        = ∑ t ∈ Finset.Icc 1 N.T, ∑ S : Finset (Fin n), (N.φ t).prob S j * h t S :=
      fun j => (hf.purchases j).symm
    simp_rw [this, Finset.mul_sum]
    have : ∀ t, ∑ S : Finset (Fin n), ∑ j, N.f j * (N.φ t).prob S j * h t S
        = ∑ j, ∑ S : Finset (Fin n), N.f j * ((N.φ t).prob S j * h t S) := by
      intro t; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    simp_rw [this]
    rw [Finset.sum_comm]
  have per : ∀ j, ∑ p ∈ N.R j, y j p * (N.f j - ∑ i, (N.a i p : ℝ) * μ i)
      ≤ M j * ∑ p ∈ N.R j, y j p := by
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [mul_comm (M j)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun p => N.f j - ∑ i, (N.a i p : ℝ) * μ i) hp) (hf.y_nonneg j p hp)
  have key : ∑ j, N.f j * ∑ p ∈ N.R j, y j p
      = ∑ j, ∑ p ∈ N.R j, y j p * (N.f j - ∑ i, (N.a i p : ℝ) * μ i)
        + ∑ i, μ i * ∑ j, ∑ p ∈ N.R j, (N.a i p : ℝ) * y j p := by
    have e : ∑ i, μ i * ∑ j, ∑ p ∈ N.R j, (N.a i p : ℝ) * y j p
        = ∑ j, ∑ p ∈ N.R j, y j p * ∑ i, (N.a i p : ℝ) * μ i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [sub_add_cancel]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => mul_comm _ _
  have cap : ∑ i, μ i * ∑ j, ∑ p ∈ N.R j, (N.a i p : ℝ) * y j p ≤ ∑ i, μ i * (N.c i : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf.capacity i) (hμ i)
  have step3 : ∑ j, M j * ∑ p ∈ N.R j, y j p ≤ ∑ t ∈ Finset.Icc 1 N.T, D t := by
    have : ∑ j, M j * ∑ p ∈ N.R j, y j p
        = ∑ t ∈ Finset.Icc 1 N.T, ∑ S : Finset (Fin n), h t S * ∑ j, (N.φ t).prob S j * M j := by
      have : ∀ j, M j * ∑ p ∈ N.R j, y j p
          = ∑ t ∈ Finset.Icc 1 N.T, ∑ S : Finset (Fin n), h t S * ((N.φ t).prob S j * M j) := by
        intro j
        rw [← hf.purchases j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this]
    refine Finset.sum_le_sum fun t ht => ?_
    calc ∑ S : Finset (Fin n), h t S * ∑ j, (N.φ t).prob S j * M j
        ≤ ∑ S : Finset (Fin n), h t S * D t := by
          refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hf.h_nonneg t ht S)
          exact Finset.le_sup' (fun S : Finset (Fin n) => ∑ j, (N.φ t).prob S j * M j)
            (Finset.mem_univ S)
      _ = D t := by rw [← Finset.sum_mul, hf.total t ht, one_mul]
  have hc : ∑ i, (N.c i : ℝ) * μ i = ∑ i, μ i * (N.c i : ℝ) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, hdual, hc]
  have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => per j)
  linarith

end Aux

section Cal
variable {n m r : ℕ} {N : Network n m r} {θ : ℝ} {γ : Fin n → Fin r → ℕ → ℝ}
  {phat : Fin n → ℕ → Fin r} {Shat : ℕ → Finset (Fin n)}

lemma term_nonneg (hsub : Substitutable N) (hcal : IsCalibration N θ γ phat Shat) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N.T) (j : Fin n) :
    0 ≤ (N.φ t).prob (Shat t) j * netRevenue N θ γ j (phat j t) t := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, ∀ k, w k = netRevenue N θ γ k (phat k t) t :=
    ⟨_, fun _ => rfl⟩
  simp_rw [← hw]
  have hmax := hcal.Shat_max t ht
  simp_rw [← hw] at hmax
  set S' := (Shat t).filter (fun k => 0 ≤ w k) with hS'
  have hle : ∀ k, (N.φ t).prob (Shat t) k * w k ≤ (N.φ t).prob S' k * w k := by
    intro k
    by_cases hk : 0 ≤ w k
    · by_cases hkS : k ∈ Shat t
      · have : k ∈ S' := by simp [hS', hkS, hk]
        exact mul_le_mul_of_nonneg_right
          (hsub t ht S' (Shat t) (Finset.filter_subset _ _) k this) hk
      · rw [(N.φ t).prob_eq_zero_of_not_mem _ _ hkS, zero_mul]
        exact mul_nonneg ((N.φ t).prob_nonneg _ _) hk
    · push_neg at hk
      have : k ∉ S' := by simp [hS', not_le.mpr hk]
      rw [(N.φ t).prob_eq_zero_of_not_mem _ _ this, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ((N.φ t).prob_nonneg _ _) hk.le
  have hsum := hmax S'
  have heq := (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).1
    (le_antisymm (Finset.sum_le_sum fun k _ => hle k) hsum) j (Finset.mem_univ j)
  rw [heq]
  by_cases hj : 0 ≤ w j
  · exact mul_nonneg ((N.φ t).prob_nonneg _ _) hj
  · have : j ∉ S' := by simp [hS', not_le.mp hj]
    rw [(N.φ t).prob_eq_zero_of_not_mem _ _ this, zero_mul]

lemma gamma_succ_le (hsub : Substitutable N) (hcal : IsCalibration N θ γ phat Shat) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N.T) {j : Fin n} {p : Fin r} (hp : p ∈ N.R j) :
    γ j p (t + 1) ≤ γ j p t := by
  rw [hcal.gamma_step t ht j p hp]
  have : 0 ≤ (N.φ t).prob (Shat t) j * (if phat j t = p then 1 else 0) *
      netRevenue N θ γ j p t := by
    by_cases h : phat j t = p
    · subst h; simpa using term_nonneg hsub hcal ht j
    · simp [h]
  linarith

lemma gamma_nonneg (hsub : Substitutable N) (hcal : IsCalibration N θ γ phat Shat) :
    ∀ t ∈ Finset.Icc 1 (N.T + 1), ∀ j, ∀ p ∈ N.R j, 0 ≤ γ j p t := by
  have : ∀ k, k ≤ N.T → ∀ j, ∀ p ∈ N.R j, 0 ≤ γ j p (N.T + 1 - k) := by
    intro k
    induction k with
    | zero => intro _ j p hp; simp [hcal.boundary j p hp]
    | succ k ih =>
      intro hk j p hp
      have ht : N.T + 1 - (k + 1) ∈ Finset.Icc 1 N.T := by
        simp only [Finset.mem_Icc]; omega
      have h1 := gamma_succ_le hsub hcal ht hp
      have e : N.T + 1 - (k + 1) + 1 = N.T + 1 - k := by omega
      rw [e] at h1
      exact le_trans (ih (by omega) j p hp) h1
  intro t ht j p hp
  simp only [Finset.mem_Icc] at ht
  have := this (N.T + 1 - t) (by omega) j p hp
  have e : N.T + 1 - (N.T + 1 - t) = t := by omega
  rwa [e] at this

lemma gamma_le_one (hsub : Substitutable N) (hcal : IsCalibration N θ γ phat Shat) :
    ∀ t ∈ Finset.Icc 1 (N.T + 1), ∀ j, ∀ p ∈ N.R j, γ j p t ≤ γ j p 1 := by
  intro t ht j p hp
  simp only [Finset.mem_Icc] at ht
  induction t, ht.1 using Nat.le_induction with
  | base => exact le_refl _
  | succ t h1 ih =>
    have := gamma_succ_le hsub hcal (t := t) (by simp only [Finset.mem_Icc]; omega) hp
    exact le_trans this (ih (by omega))

lemma gamma_sum_step (hcal : IsCalibration N θ γ phat Shat) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N.T) :
    ∑ j, ∑ p ∈ N.R j, γ j p t =
      ∑ j, (N.φ t).prob (Shat t) j * netRevenue N θ γ j (phat j t) t
        + ∑ j, ∑ p ∈ N.R j, γ j p (t + 1) := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∑ p ∈ N.R j, γ j p t = ∑ p ∈ N.R j,
      ((N.φ t).prob (Shat t) j * (if phat j t = p then 1 else 0) * netRevenue N θ γ j p t
        + γ j p (t + 1)) :=
    Finset.sum_congr rfl fun p hp => hcal.gamma_step t ht j p hp
  rw [this, Finset.sum_add_distrib]
  congr 1
  have h2 : ∀ p ∈ N.R j, (N.φ t).prob (Shat t) j * (if phat j t = p then 1 else 0) *
      netRevenue N θ γ j p t =
      if phat j t = p then (N.φ t).prob (Shat t) j * netRevenue N θ γ j (phat j t) t else 0 := by
    intro p _
    by_cases h : phat j t = p
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
  simp [hcal.phat_mem t ht j]

lemma sumV_eq (hcal : IsCalibration N θ γ phat Shat) :
    ∑ t ∈ Finset.Icc 1 N.T, ∑ j, (N.φ t).prob (Shat t) j * netRevenue N θ γ j (phat j t) t
      = ∑ j, ∑ p ∈ N.R j, γ j p 1 := by
  set G : ℕ → ℝ := fun t => ∑ j, ∑ p ∈ N.R j, γ j p t with hG
  have hG1 : G (N.T + 1) = 0 := by
    simp only [hG]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p hp => hcal.boundary j p hp
  have : ∀ t ∈ Finset.Icc 1 N.T,
      ∑ j, (N.φ t).prob (Shat t) j * netRevenue N θ γ j (phat j t) t = G t - G (t + 1) := by
    intro t ht
    have := gamma_sum_step hcal ht
    simp only [hG]; linarith
  rw [Finset.sum_congr rfl this]
  have h2 : ∑ t ∈ Finset.Icc 1 N.T, (G t - G (t + 1)) = G 1 - G (N.T + 1) := by
    have := Finset.sum_range_sub' (fun i => G (i + 1)) N.T
    rw [← this]
    rw [Finset.range_eq_Ico]
    have := Finset.sum_Ico_add' (fun t => G t - G (t + 1)) 0 N.T 1
    simp only [zero_add] at this
    rw [show Finset.Icc 1 N.T = Finset.Ico 1 (N.T + 1) from rfl, ← this]
  rw [h2, hG1]; simp [hG]

end Cal

end FlexibleNRM

open FlexibleNRM

theorem solution {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    {θ : ℝ} (hθ : 1 ≤ θ) {γ : Fin n → Fin r → ℕ → ℝ} {phat : Fin n → ℕ → Fin r}
    {Shat : ℕ → Finset (Fin n)} (hcal : IsCalibration N θ γ phat Shat) :
    zLP N ≤ (1 + θ * (maxResources N : ℝ)) * ∑ j, ∑ p ∈ N.R j, γ j p 1 := by
  classical
  have hθ0 : 0 ≤ θ := by linarith
  have hnn := gamma_nonneg hsub hcal
  have hnn1 : ∀ j, ∀ p ∈ N.R j, 0 ≤ γ j p 1 :=
    fun j p hp => hnn 1 (by simp only [Finset.mem_Icc]; omega) j p hp
  set μ : Fin m → ℝ := fun i =>
    θ / (N.c i : ℝ) * ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q 1 with hμdef
  have hX : ∀ i, 0 ≤ ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q 1 := fun i =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q hq =>
      mul_nonneg (Nat.cast_nonneg _) (hnn1 k q hq)
  have hμ : ∀ i, 0 ≤ μ i := fun i =>
    mul_nonneg (div_nonneg hθ0 (Nat.cast_nonneg _)) (hX i)
  refine (weak_dual N μ hμ).trans ?_
  have hc : ∀ i, (0 : ℝ) < N.c i := fun i => by exact_mod_cast N.c_pos i
  -- per-period bound
  have h1 : ∑ t ∈ Finset.Icc 1 N.T,
      Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) =>
        ∑ j, (N.φ t).prob S j *
          (N.R j).sup' (N.R_nonempty j) (fun p => N.f j - ∑ i, (N.a i p : ℝ) * μ i))
      ≤ ∑ t ∈ Finset.Icc 1 N.T,
          ∑ j, (N.φ t).prob (Shat t) j * netRevenue N θ γ j (phat j t) t := by
    refine Finset.sum_le_sum fun t ht => ?_
    refine Finset.sup'_le _ _ fun S _ => ?_
    calc ∑ j, (N.φ t).prob S j *
          (N.R j).sup' (N.R_nonempty j) (fun p => N.f j - ∑ i, (N.a i p : ℝ) * μ i)
        ≤ ∑ j, (N.φ t).prob S j * netRevenue N θ γ j (phat j t) t := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
            ((N.φ t).prob_nonneg _ _)
          refine Finset.sup'_le _ _ fun p hp => ?_
          refine le_trans ?_ (hcal.phat_max t ht j p hp)
          unfold netRevenue opportunityCost
          have hA : ∑ i, (N.a i p : ℝ) * μ i
              = ∑ i ∈ N.A p, μ i := by
            simp [Network.a, Finset.sum_ite_mem]
          rw [hA]
          have : θ * ∑ i ∈ N.A p, 1 / (N.c i : ℝ) *
              ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q (t + 1) ≤ ∑ i ∈ N.A p, μ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [hμdef]
            have : ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q (t + 1)
                ≤ ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q 1 :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun q hq =>
                mul_le_mul_of_nonneg_left
                  (gamma_le_one hsub hcal (t + 1)
                    (by simp only [Finset.mem_Icc] at ht ⊢; omega) k q hq) (Nat.cast_nonneg _)
            have h3 := mul_le_mul_of_nonneg_left this
              (div_nonneg hθ0 (Nat.cast_nonneg (N.c i)) : (0:ℝ) ≤ θ / (N.c i : ℝ))
            calc θ * (1 / (N.c i : ℝ) * ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q (t + 1))
                = θ / (N.c i : ℝ) * ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q (t + 1) := by
                  ring
              _ ≤ _ := h3
          linarith
      _ ≤ ∑ j, (N.φ t).prob (Shat t) j * netRevenue N θ γ j (phat j t) t :=
          hcal.Shat_max t ht S
  -- capacity term
  have h3 : ∑ i, (N.c i : ℝ) * μ i ≤ θ * (maxResources N : ℝ) * ∑ j, ∑ p ∈ N.R j, γ j p 1 := by
    have e : ∀ i, (N.c i : ℝ) * μ i = θ * ∑ k, ∑ q ∈ N.R k, (N.a i q : ℝ) * γ k q 1 := by
      intro i; simp only [hμdef]; field_simp [(hc i).ne']
    simp_rw [e]
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hθ0
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [← Finset.sum_mul]
    have hcard : ∑ i, (N.a i q : ℝ) = ((N.A q).card : ℝ) := by
      simp [Network.a, Finset.sum_boole]
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ (hnn1 k q hq)
    have : (N.A q).card ≤ maxResources N :=
      le_trans (Finset.le_sup (f := fun p => (N.A p).card) hq)
        (Finset.le_sup (f := fun j => (N.R j).sup fun p => (N.A p).card) (Finset.mem_univ k))
    exact_mod_cast this
  have h2 := sumV_eq hcal
  unfold dualObjective
  nlinarith [h1, h2, h3]

