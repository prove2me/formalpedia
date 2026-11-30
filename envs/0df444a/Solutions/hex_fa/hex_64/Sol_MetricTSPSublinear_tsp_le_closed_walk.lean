-- Prove2me | solution 1 for MetricTSPSublinear.tsp_le_closed_walk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:17:09.35832+00:00
-- url     : https://prove2.me/submissions/d03580cc-e7d7-40ec-87a3-84f021265f9b

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

theorem solution {n k : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (f : Fin k → Fin n) (hf : Function.Surjective f) :
    MetricTSP.tspOpt d ≤ ∑ i, d (f i) (f (finRotate k i)) := by
  classical
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hkpos : 0 < k := by
    obtain ⟨i, _⟩ := hf 0
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  set a : ℕ → Fin (N + 1) := fun t => f ⟨t % (K + 1), Nat.mod_lt _ (by omega)⟩ with ha
  set w : ℕ → ℝ := fun t => d (a t) (a (t + 1)) with hw
  have hchain : ∀ s L, d (a s) (a (s + L)) ≤ ∑ t ∈ Finset.Ico s (s + L), w t := by
    intro s L
    induction L with
    | zero => simp [(hd.1 _ _).2 rfl]
    | succ L ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      exact (hd.2.2 _ (a (s + L)) _).trans (by simp only [hw]; linarith)
  have hper : ∀ t, w (t + (K + 1)) = w t := by
    have ha_per : ∀ t, a (t + (K + 1)) = a t := by
      intro t; simp only [ha]; congr 1; ext; simp
    intro t
    simp only [hw]
    rw [show t + (K + 1) + 1 = (t + 1) + (K + 1) by ring, ha_per, ha_per]
  have hpsum : ∀ s, ∑ t ∈ Finset.Ico s (s + (K + 1)), w t = ∑ t ∈ Finset.range (K + 1), w t := by
    intro s
    induction s with
    | zero => rw [Finset.range_eq_Ico, zero_add]
    | succ s ih =>
      have h1 := Finset.sum_Ico_succ_top (f := w) (show s ≤ s + (K + 1) by omega)
      have h2 := Finset.sum_eq_sum_Ico_succ_bot (f := w) (show s < s + (K + 1) + 1 by omega)
      rw [show s + 1 + (K + 1) = s + (K + 1) + 1 by ring]
      rw [hper s] at h1
      linarith
  have hwalk : ∑ i, d (f i) (f (finRotate (K + 1) i)) = ∑ t ∈ Finset.range (K + 1), w t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hw, ha]
    congr 2
    · ext; simp [Nat.mod_eq_of_lt i.isLt]
    · ext; rw [finRotate_apply, Fin.val_add]
      simp [Nat.add_mod_mod]
  -- first occurrences along the walk
  set P : Finset (Fin (K + 1)) := Finset.univ.filter (fun i => ∀ j, j < i → f j ≠ f i) with hP
  have hinjP : ∀ x ∈ P, ∀ y ∈ P, f x = f y → x = y := by
    intro x hx y hy hxy
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hy x h)
    · exact h
    · exact absurd hxy.symm (hx y h)
  have himg : P.image f = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun v => ?_)
    have hne : (Finset.univ.filter (fun i => f i = v)).Nonempty := by
      obtain ⟨i, hi⟩ := hf v
      exact ⟨i, by simp [hi]⟩
    set i0 := (Finset.univ.filter (fun i => f i = v)).min' hne with hi0
    have hi0mem := Finset.min'_mem _ hne
    rw [← hi0] at hi0mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0mem
    refine Finset.mem_image.mpr ⟨i0, ?_, hi0mem⟩
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj hfj
    have : i0 ≤ j := Finset.min'_le _ j (by simp [hfj, hi0mem])
    exact absurd hj (not_lt.mpr this)
  have hPcard : P.card = N + 1 := by
    rw [← Finset.card_image_of_injOn (fun x hx y hy h => hinjP x hx y hy h), himg]
    simp
  set q := P.orderEmbOfFin hPcard with hq
  have hginj : Function.Injective (fun j => f (q j)) := by
    intro x y hxy
    exact q.injective (hinjP _ (Finset.orderEmbOfFin_mem P hPcard x) _
      (Finset.orderEmbOfFin_mem P hPcard y) hxy)
  set σ : Equiv.Perm (Fin (N + 1)) :=
    Equiv.ofBijective (fun j => f (q j)) (Finite.injective_iff_bijective.mp hginj)
  have hσ : ∀ j, σ j = f (q j) := fun j => rfl
  set Q : ℕ → ℕ := fun j => if h : j < N + 1 then (q ⟨j, h⟩ : ℕ) else (q ⟨0, by omega⟩ : ℕ) + (K + 1)
    with hQ
  have hQlt : ∀ j (h : j < N + 1), Q j = (q ⟨j, h⟩ : ℕ) := fun j h => by simp only [hQ]; rw [dif_pos h]
  have hQm : Q (N + 1) = (q ⟨0, by omega⟩ : ℕ) + (K + 1) := by simp [hQ]
  have hqmono : ∀ i j : Fin (N + 1), i ≤ j → (q i : ℕ) ≤ q j := fun i j h => q.monotone h
  have hQstep : ∀ j < N + 1, Q j ≤ Q (j + 1) := by
    intro j hj
    rw [hQlt j hj]
    by_cases hj1 : j + 1 < N + 1
    · rw [hQlt (j + 1) hj1]; exact hqmono _ _ (by simp [Fin.le_iff_val_le_val])
    · have : j + 1 = N + 1 := by omega
      rw [this, hQm]; have := (q ⟨j, hj⟩).isLt; omega
  have hQ0 : ∀ j ≤ N + 1, Q 0 ≤ Q j := by
    intro j hj
    rw [hQlt 0 (by omega)]
    rcases Nat.lt_or_ge j (N + 1) with h | h
    · rw [hQlt j h]; exact hqmono _ _ (by simp [Fin.le_iff_val_le_val])
    · rw [show j = N + 1 by omega, hQm]; omega
  have haq : ∀ j : Fin (N + 1), a (q j) = f (q j) := by
    intro j; simp only [ha]; congr 1; ext; simp [Nat.mod_eq_of_lt (q j).isLt]
  have hedge : ∀ j : Fin (N + 1), d (σ j) (σ (finRotate (N + 1) j)) =
      d (a (Q j)) (a (Q (j + 1))) := by
    intro j
    simp only [hσ]
    rw [hQlt j j.isLt, haq]
    congr 1
    by_cases hj : j = Fin.last N
    · subst hj
      rw [finRotate_last, show (Fin.last N : ℕ) + 1 = N + 1 by simp, hQm]
      simp only [ha]; congr 1; ext; simp [Nat.mod_eq_of_lt (q 0).isLt]
    · have hv := coe_finRotate_of_ne_last hj
      have hlt : (j : ℕ) + 1 < N + 1 := by rw [← hv]; exact (finRotate (N + 1) j).isLt
      rw [hQlt _ hlt]
      have : finRotate (N + 1) j = ⟨(j : ℕ) + 1, hlt⟩ := Fin.ext hv
      rw [this, haq]
  set F : ℕ → ℝ := fun j => ∑ t ∈ Finset.Ico (Q j) (Q (j + 1)), w t with hF
  have htele : ∀ j ≤ N + 1, ∑ i ∈ Finset.range j, F i = ∑ t ∈ Finset.Ico (Q 0) (Q j), w t := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, ih (by omega), hF]
      exact Finset.sum_Ico_consecutive w (hQ0 j (by omega)) (hQstep j (by omega))
  have hcost : MetricTSP.tourCost d σ ≤ ∑ i, d (f i) (f (finRotate (K + 1) i)) := by
    unfold MetricTSP.tourCost
    calc ∑ j, d (σ j) (σ (finRotate (N + 1) j))
        ≤ ∑ j : Fin (N + 1), F j := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hedge]
          have hle := hQstep j j.isLt
          have := hchain (Q j) (Q (j + 1) - Q j)
          rwa [Nat.add_sub_cancel' hle] at this
      _ = ∑ t ∈ Finset.Ico (Q 0) (Q (N + 1)), w t := by
          rw [Fin.sum_univ_eq_sum_range (fun j => F j), htele _ le_rfl]
      _ = ∑ t ∈ Finset.range (K + 1), w t := by
          rw [hQm, hQlt 0 (by omega)]; exact hpsum _
      _ = ∑ i, d (f i) (f (finRotate (K + 1) i)) := hwalk.symm
  unfold MetricTSP.tspOpt
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨σ, rfl⟩) hcost
  rintro t ⟨τ, rfl⟩
  exact Finset.sum_nonneg (fun i _ => hnn _ _)
