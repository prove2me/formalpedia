-- Prove2me | solution 1 for FlexibleNRM.proposition_5_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:30:00.746272+00:00
-- url     : https://prove2.me/submissions/20912bff-2520-496e-a482-24f8154bef4c

import Mathlib
import Definitions.hex_08.hex_0c.Def_FlexibleNRM_Substitutable
import Definitions.hex_3d.hex_ba.Def_FlexibleNRM_IsCalibration
import Definitions.hex_d0.hex_8f.Def_FlexibleNRM_IsApproxPolicy
import Definitions.hex_cd.hex_8c.Def_FlexibleNRM_policyValue

open FlexibleNRM
/-- Termwise, `φ_jt(S) b_j⁺ ≤ φ_jt(S') b_j` with `S' = {k ∈ S | b_k > 0}`. -/
theorem flexNRM_drop_term {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 N.T) (b : Fin n → ℝ) (S : Finset (Fin n)) (k : Fin n) :
    (N.φ t).prob S k * max (b k) 0 ≤ (N.φ t).prob (S.filter fun k => 0 < b k) k * b k := by
  set S' := S.filter fun k => 0 < b k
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

theorem flexNRM_lemma_5_2 {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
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

/-- `Ψ̂_t` is bounded on slack vectors `0 ≤ w ≤ c`. -/
theorem flexNRM_vfaResource_le {n m r : ℕ} (N : Network n m r) (γ : Fin n → Fin r → ℕ → ℝ)
    (t : ℕ) (w : Fin m → ℕ) (hw : ∀ i, w i ≤ N.c i) :
    vfaResource N γ t (fun i => (w i : ℤ)) ≤ ∑ j, ∑ p ∈ N.R j, |γ j p t| := by
  unfold vfaResource
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ psi N p (fun i => (w i : ℤ)) := by
    unfold psi
    refine Finset.le_inf' _ _ fun i _ => ?_
    push_cast
    positivity
  have h1 : psi N p (fun i => (w i : ℤ)) ≤ 1 := by
    unfold psi
    obtain ⟨i, hi⟩ := N.A_nonempty p
    refine (Finset.inf'_le _ hi).trans ?_
    push_cast
    have hc : (0 : ℝ) < N.c i := by exact_mod_cast N.c_pos i
    rw [div_le_one hc]
    exact_mod_cast hw i
  calc γ j p t * psi N p (fun i => (w i : ℤ))
      ≤ |γ j p t| * psi N p (fun i => (w i : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |γ j p t| := mul_le_of_le_one_right (abs_nonneg _) h1

theorem flexNRM_lemma_5_3 {n m r : ℕ} (N : Network n m r) (γ : Fin n → Fin r → ℕ → ℝ) (t : ℕ)
    (x : Fin n → ℕ) (y : Fin n → Fin r → ℕ) (hy : y ∈ routeAssignments N x)
    (j : Fin n) (p : Fin r) (hp : p ∈ N.R j) (w : Fin m → ℤ)
    (hw : ∀ i, w i = (N.c i : ℤ) - ∑ k, ∑ q ∈ N.R k, (N.a i q : ℤ) * (y k q : ℤ))
    (hw1 : ∀ i ∈ N.A p, 1 ≤ w i) :
    Feasible N (x + Pi.single j 1) ∧
      vfaResource N γ t (w - ∑ i ∈ N.A p, Pi.single i 1) ≤
        vfa N γ t (x + Pi.single j 1) := by
  obtain ⟨hrow, hcap⟩ := hy
  set y' : Fin n → Fin r → ℕ := fun k q => y k q + if k = j ∧ q = p then 1 else 0 with hy'
  have hrow' : ∀ k, ∑ q ∈ N.R k, y' k q = (x + Pi.single j 1 : Fin n → ℕ) k := by
    intro k
    simp only [hy', Finset.sum_add_distrib, hrow, Pi.add_apply]
    by_cases hk : k = j
    · subst hk; simp [hp]
    · simp [hk]
  have huse : ∀ i, ∑ k, ∑ q ∈ N.R k, N.a i q * y' k q =
      ∑ k, ∑ q ∈ N.R k, N.a i q * y k q + N.a i p := by
    intro i
    simp only [hy', mul_add, Finset.sum_add_distrib]
    congr 1
    simp [mul_ite, ite_and, hp]
  have hle : ∀ i, ∑ k, ∑ q ∈ N.R k, N.a i q * y k q + N.a i p ≤ N.c i := by
    intro i
    by_cases hi : i ∈ N.A p
    · have h1 := hw1 i hi
      rw [hw i] at h1
      have : N.a i p = 1 := by simp [Network.a, hi]
      rw [this]
      have : ((∑ k, ∑ q ∈ N.R k, N.a i q * y k q : ℕ) : ℤ) =
          ∑ k, ∑ q ∈ N.R k, (N.a i q : ℤ) * (y k q : ℤ) := by push_cast; rfl
      omega
    · have : N.a i p = 0 := by simp [Network.a, hi]
      rw [this, add_zero]
      exact hcap i
  set w' : Fin m → ℕ := fun i => N.c i - (∑ k, ∑ q ∈ N.R k, N.a i q * y k q + N.a i p)
    with hw'
  have heq : ∀ i, ∑ k, ∑ q ∈ N.R k, N.a i q * y' k q + w' i = N.c i := by
    intro i
    rw [huse i, hw']
    have := hle i
    simp only
    omega
  have hcast : (fun i => (w' i : ℤ)) = w - ∑ i ∈ N.A p, Pi.single i 1 := by
    funext i
    have hs : (∑ l ∈ N.A p, (Pi.single l 1 : Fin m → ℤ)) i = (N.a i p : ℤ) := by
      rw [Finset.sum_apply]
      simp only [Pi.single_apply]
      rw [Finset.sum_ite_eq]
      simp [Network.a]
    rw [Pi.sub_apply, hs, hw i, hw']
    have := hle i
    simp only
    push_cast [Nat.cast_sub this]
    ring
  refine ⟨⟨y', fun k => hrow' k, fun i => (huse i).symm ▸ hle i⟩, ?_⟩
  unfold vfa
  refine le_csSup ⟨∑ j, ∑ p ∈ N.R j, |γ j p t|, ?_⟩ ⟨y', w', hrow', heq, by rw [hcast]⟩
  rintro v ⟨y₀, w₀, -, hc, rfl⟩
  exact flexNRM_vfaResource_le N γ t w₀ fun i => by have := hc i; omega

theorem flexNRM_psi_nonneg {n m r : ℕ} (N : Network n m r) (p : Fin r) (w : Fin m → ℕ) :
    0 ≤ psi N p (fun i => (w i : ℤ)) := by
  unfold psi
  refine Finset.le_inf' _ _ fun i _ => ?_
  push_cast
  positivity

theorem flexNRM_psi_le_one {n m r : ℕ} (N : Network n m r) (p : Fin r) (w : Fin m → ℕ)
    (hw : ∀ i, w i ≤ N.c i) : psi N p (fun i => (w i : ℤ)) ≤ 1 := by
  unfold psi
  obtain ⟨i, hi⟩ := N.A_nonempty p
  refine (Finset.inf'_le _ hi).trans ?_
  push_cast
  have hc : (0 : ℝ) < N.c i := by exact_mod_cast N.c_pos i
  rw [div_le_one hc]
  exact_mod_cast hw i

/-- A feasible slack vector bounds `Ĵ_t(x)` from below. -/
theorem flexNRM_le_vfa {n m r : ℕ} (N : Network n m r) (γ : Fin n → Fin r → ℕ → ℝ) (t : ℕ)
    (x : Fin n → ℕ) (y : Fin n → Fin r → ℕ) (w : Fin m → ℕ)
    (hrow : ∀ j, ∑ p ∈ N.R j, y j p = x j)
    (heq : ∀ i, ∑ j, ∑ p ∈ N.R j, N.a i p * y j p + w i = N.c i) :
    vfaResource N γ t (fun i => (w i : ℤ)) ≤ vfa N γ t x := by
  unfold vfa
  refine le_csSup ⟨∑ j, ∑ p ∈ N.R j, |γ j p t|, ?_⟩ ⟨y, w, hrow, heq, rfl⟩
  rintro v ⟨y₀, w₀, -, hc, rfl⟩
  exact flexNRM_vfaResource_le N γ t w₀ fun i => by have := hc i; omega

open scoped Classical in
/-- Raising the continuation values on feasible successors and at `x` raises the objective of
(2), (7), (11) plus the continuation value at `x`. -/
theorem flexNRM_av_mono {n m r : ℕ} (N : Network n m r) (t : ℕ) (V W : (Fin n → ℕ) → ℝ)
    (x : Fin n → ℕ) (S : Finset (Fin n)) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ j, Feasible N (x + Pi.single j 1) → W (x + Pi.single j 1) ≤ V (x + Pi.single j 1)) :
    ∑ j, (N.φ t).prob S j * (if Feasible N (x + Pi.single j 1) then 1 else 0) *
        (N.f j + W (x + Pi.single j 1) - a) + a ≤
      ∑ j, (N.φ t).prob S j * (if Feasible N (x + Pi.single j 1) then 1 else 0) *
        (N.f j + V (x + Pi.single j 1) - b) + b := by
  classical
  set q : Fin n → ℝ := fun j =>
    (N.φ t).prob S j * (if Feasible N (x + Pi.single j 1) then 1 else 0) with hq
  have hq0 : ∀ j, 0 ≤ q j := fun j => by
    simp only [hq]; split_ifs <;> simp [(N.φ t).prob_nonneg]
  have hq1 : ∑ j, q j ≤ 1 := by
    calc ∑ j, q j ≤ ∑ j, (N.φ t).prob S j := Finset.sum_le_sum fun j _ => by
            simp only [hq]; split_ifs <;> simp [(N.φ t).prob_nonneg]
      _ = ∑ j ∈ S, (N.φ t).prob S j := by
            rw [Finset.sum_subset (Finset.subset_univ S) fun j _ hj =>
              (N.φ t).prob_eq_zero_of_not_mem S j hj]
      _ ≤ 1 := (N.φ t).sum_prob_le_one S
  have hterm : ∀ j, q j * (N.f j + W (x + Pi.single j 1)) ≤
      q j * (N.f j + V (x + Pi.single j 1)) := by
    intro j
    by_cases hf : Feasible N (x + Pi.single j 1)
    · exact mul_le_mul_of_nonneg_left (by linarith [h j hf]) (hq0 j)
    · simp [hq, hf]
  have e : ∀ (U : (Fin n → ℕ) → ℝ) (c : ℝ),
      ∑ j, q j * (N.f j + U (x + Pi.single j 1) - c) + c =
        ∑ j, q j * (N.f j + U (x + Pi.single j 1)) + c * (1 - ∑ j, q j) := by
    intro U c
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  change ∑ j, q j * (N.f j + W (x + Pi.single j 1) - a) + a ≤
    ∑ j, q j * (N.f j + V (x + Pi.single j 1) - b) + b
  rw [e W a, e V b]
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  nlinarith

theorem flexNRM_step {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    {θ : ℝ} (hθ : 1 ≤ θ) {γ : Fin n → Fin r → ℕ → ℝ} {phat : Fin n → ℕ → Fin r}
    {Shat : ℕ → Finset (Fin n)} (hcal : IsCalibration N θ γ phat Shat)
    {Sapp : ℕ → (Fin n → ℕ) → Finset (Fin n)} (hpol : IsApproxPolicy N γ Sapp)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 N.T)
    (ih : ∀ z, Feasible N z → vfa N γ (t + 1) z ≤ policyValue N Sapp (t + 1) z)
    (x : Fin n → ℕ) (hx : Feasible N x) :
    vfa N γ t x ≤ policyValue N Sapp t x := by
  classical
  have htT : t ≤ N.T := (Finset.mem_Icc.mp ht).2
  have ht1 : t + 1 ∈ Finset.Icc 1 (N.T + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  set J := vfa N γ (t + 1) with hJ
  set U := fun z => policyValue N Sapp (t + 1) z with hU
  have hUt : policyValue N Sapp t x =
      assortmentValue N t U x (Sapp t x) + U x := by
    rw [policyValue, dif_pos htT]
  -- Step A: `U_{t+1} ≥ Ĵ_{t+1}` by induction.
  have hA : assortmentValue N t J x (Sapp t x) + J x ≤ policyValue N Sapp t x := by
    rw [hUt]
    unfold assortmentValue
    exact flexNRM_av_mono N t U J x (Sapp t x) (J x) (U x) (ih x hx) fun j hj => ih _ hj
  refine le_trans ?_ hA
  unfold vfa
  obtain ⟨y0, hrow0, hcap0⟩ := hx
  refine csSup_le ⟨_, y0, fun i => N.c i - ∑ j, ∑ p ∈ N.R j, N.a i p * y0 j p, hrow0,
    fun i => Nat.add_sub_cancel' (hcap0 i), rfl⟩ ?_
  rintro v ⟨y, w, hrow, heq, rfl⟩
  set P := vfaResource N γ (t + 1) (fun i => (w i : ℤ)) with hP
  have hPJ : P ≤ J x := flexNRM_le_vfa N γ (t + 1) x y w hrow heq
  set g : Fin n → ℝ := fun j =>
    (if Feasible N (x + Pi.single j 1) then 1 else 0) * (N.f j + J (x + Pi.single j 1) - P)
    with hg
  set S' := (Shat t).filter fun k => 0 < g k with hS'
  -- Step B: the approximate policy is greedy.
  have hB := hpol t ht x ⟨y0, hrow0, hcap0⟩ S'
  -- Step C: compare with `S'`.
  have hC : ∑ j, (N.φ t).prob S' j * g j + P ≤ assortmentValue N t J x S' + J x := by
    have := flexNRM_av_mono N t J J x S' P (J x) hPJ fun j _ => le_refl _
    unfold assortmentValue
    simpa only [hg, mul_assoc] using this
  have hD : ∑ j, (N.φ t).prob (Shat t) j * max (g j) 0 ≤ ∑ j, (N.φ t).prob S' j * g j :=
    Finset.sum_le_sum fun k _ => flexNRM_drop_term N hsub t ht g (Shat t) k
  have hw0 : (0 : Fin m → ℤ) ≤ fun i => (w i : ℤ) := fun i => by simp
  have hwc : ∀ i, w i ≤ N.c i := fun i => by have := heq i; omega
  -- Decomposition of `Ψ̂_t(w)` through (6).
  have hdec : vfaResource N γ t (fun i => (w i : ℤ)) = P +
      ∑ j, (N.φ t).prob (Shat t) j * (netRevenue N θ γ j (phat j t) t *
        psi N (phat j t) (fun i => (w i : ℤ))) := by
    rw [hP]
    unfold vfaResource
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun p hp => by rw [hcal.gamma_step t ht j p hp]]
    simp only [add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    rw [add_comm]
    congr 1
    rw [Finset.sum_ite_eq (N.R j) (phat j t)]
    rw [if_pos (hcal.phat_mem t ht j)]
    ring
  -- Termwise bound.
  have hterm : ∀ j, netRevenue N θ γ j (phat j t) t * psi N (phat j t) (fun i => (w i : ℤ)) ≤
      max (g j) 0 := by
    intro j
    set p := phat j t with hp
    have hpR : p ∈ N.R j := hcal.phat_mem t ht j
    set ψ := psi N p (fun i => (w i : ℤ)) with hψ
    have hψ0 : 0 ≤ ψ := flexNRM_psi_nonneg N p w
    have hψ1 : ψ ≤ 1 := flexNRM_psi_le_one N p w hwc
    rcases hψ0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact le_max_right _ _
    have hw1 : ∀ i ∈ N.A p, 1 ≤ ((w i : ℕ) : ℤ) := by
      intro i hi
      have hle : ψ ≤ (((w i : ℕ) : ℤ) : ℝ) / (N.c i : ℝ) :=
        Finset.inf'_le (fun i => (((w i : ℕ) : ℤ) : ℝ) / (N.c i : ℝ)) hi
      have hc : (0 : ℝ) < N.c i := by exact_mod_cast N.c_pos i
      have : (0 : ℝ) < (((w i : ℕ) : ℤ) : ℝ) := (div_pos_iff_of_pos_right hc).mp (hpos.trans_le hle)
      have : (0 : ℤ) < ((w i : ℕ) : ℤ) := by exact_mod_cast this
      omega
    have hwi : ∀ i, ((w i : ℕ) : ℤ) =
        (N.c i : ℤ) - ∑ k, ∑ q ∈ N.R k, (N.a i q : ℤ) * (y k q : ℤ) := by
      intro i
      have := heq i
      have h2 : ((∑ k, ∑ q ∈ N.R k, N.a i q * y k q : ℕ) : ℤ) =
          ∑ k, ∑ q ∈ N.R k, (N.a i q : ℤ) * (y k q : ℤ) := by push_cast; rfl
      omega
    obtain ⟨hfeas, h53⟩ := flexNRM_lemma_5_3 N γ (t + 1) x y ⟨hrow, fun i => by
      have := heq i; omega⟩ j p hpR (fun i => (w i : ℤ)) hwi hw1
    have h52 := flexNRM_lemma_5_2 N hsub hθ hcal (t + 1) ht1 p (fun i => (w i : ℤ)) hw0
    have hopp : 0 ≤ opportunityCost N γ p (t + 1) := by
      unfold opportunityCost
      refine Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q hq => ?_
      exact mul_nonneg (by positivity)
        ((flexNRM_gamma_antitone N hsub hθ hcal k q hq).2.2 (t + 1) ht1)
    have hgj : netRevenue N θ γ j p t ≤ g j := by
      simp only [hg, if_pos hfeas, one_mul]
      unfold netRevenue
      nlinarith
    calc netRevenue N θ γ j p t * ψ ≤ max (netRevenue N θ γ j p t) 0 * ψ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hψ0
      _ ≤ max (netRevenue N θ γ j p t) 0 :=
          mul_le_of_le_one_right (le_max_right _ _) hψ1
      _ ≤ max (g j) 0 := max_le_max hgj le_rfl
  have hE : vfaResource N γ t (fun i => (w i : ℤ)) ≤
      P + ∑ j, (N.φ t).prob (Shat t) j * max (g j) 0 := by
    rw [hdec]
    exact add_le_add_right (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hterm j) ((N.φ t).prob_nonneg _ _)) P
  linarith

theorem solution {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    {θ : ℝ} (hθ : 1 ≤ θ) {γ : Fin n → Fin r → ℕ → ℝ} {phat : Fin n → ℕ → Fin r}
    {Shat : ℕ → Finset (Fin n)} (hcal : IsCalibration N θ γ phat Shat)
    {Sapp : ℕ → (Fin n → ℕ) → Finset (Fin n)} (hpol : IsApproxPolicy N γ Sapp)
    (x : Fin n → ℕ) (hx : Feasible N x) (t : ℕ) (ht : t ∈ Finset.Icc 1 (N.T + 1)) :
    vfa N γ t x ≤ policyValue N Sapp t x := by
  have key : ∀ k t, t ∈ Finset.Icc 1 (N.T + 1) → N.T + 1 - t = k →
      ∀ x, Feasible N x → vfa N γ t x ≤ policyValue N Sapp t x := by
    intro k
    induction k with
    | zero =>
      intro t ht hk x hx
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      have hT : t = N.T + 1 := by omega
      subst hT
      rw [policyValue, dif_neg (by omega)]
      unfold vfa
      obtain ⟨y0, hrow0, hcap0⟩ := hx
      refine csSup_le ⟨_, y0, fun i => N.c i - ∑ j, ∑ p ∈ N.R j, N.a i p * y0 j p, hrow0,
        fun i => Nat.add_sub_cancel' (hcap0 i), rfl⟩ ?_
      rintro v ⟨y, w, -, -, rfl⟩
      unfold vfaResource
      refine le_of_eq (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p hp => ?_)
      rw [hcal.boundary j p hp, zero_mul]
    | succ k ihk =>
      intro t ht hk x hx
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      exact flexNRM_step N hsub hθ hcal hpol t (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
        (fun z hz => ihk (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) z hz) x hx
  exact key _ t ht rfl x hx
