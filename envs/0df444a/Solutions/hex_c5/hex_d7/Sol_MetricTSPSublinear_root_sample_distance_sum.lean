-- Prove2me | solution 1 for MetricTSPSublinear.root_sample_distance_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:04:46.012131+00:00
-- url     : https://prove2.me/submissions/219bcc2b-c724-407a-834e-b783d2bd5e96

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3
import Theorems.hex_3b.hex_35.Thm_MetricTSPSublinear_sample_distance_sum
import Theorems.hex_46.hex_65.Thm_MetricTSPSublinear_sample_hits_large_sets

open MetricTSPSublinear

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (s k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ((Finset.univ.filter (fun u : Fin s → Fin n =>
        ¬ ∃ h : (Finset.univ.image u).Nonempty,
          ∑ v, (Finset.univ.image u).inf' h (fun x => d v x) ≤ 2 * k * DoublingMST.mstWeight d)).card : ℝ) ≤
      (n : ℝ) * ((n : ℝ) ^ s * Real.exp (-(k : ℝ) * s / n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- an optimal tour
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (m + 1)), MetricTSP.tourCost d π = MetricTSP.tspOpt d := by
    have hfin : {t : ℝ | ∃ π : Equiv.Perm (Fin (m + 1)), t = MetricTSP.tourCost d π}.Finite := by
      have : {t : ℝ | ∃ π : Equiv.Perm (Fin (m + 1)), t = MetricTSP.tourCost d π} =
          Set.range (fun π : Equiv.Perm (Fin (m + 1)) => MetricTSP.tourCost d π) := by
        ext t; simp [eq_comm]
      rw [this]; exact Set.finite_range _
    have hne : {t : ℝ | ∃ π : Equiv.Perm (Fin (m + 1)), t = MetricTSP.tourCost d π}.Nonempty :=
      ⟨_, 1, rfl⟩
    obtain ⟨π, hπ⟩ := hne.csInf_mem hfin
    exact ⟨π, by unfold MetricTSP.tspOpt; exact hπ.symm⟩
  have hTSP : MetricTSP.tourCost d π ≤ 2 * DoublingMST.mstWeight d := by
    rw [hπ]; have := (claim_3_3 d hd).2; have := (claim_3_2 d hd).2; linarith
  -- windows along the tour
  set A : Fin (m + 1) → Finset (Fin (m + 1)) :=
    fun j => Finset.univ.image (fun t : Fin k => π (j + Fin.castLE hkn t)) with hA
  have hAcard : ∀ j, k ≤ (A j).card := by
    intro j
    rw [hA, Finset.card_image_of_injective]
    · simp
    · intro t t' h
      have := π.injective h
      exact Fin.castLE_injective hkn (add_left_cancel this)
  have hiter : ∀ (i : Fin (m + 1)) (t : ℕ) (ht : t < m + 1),
      (finRotate (m + 1))^[t] i = i + ⟨t, ht⟩ := by
    intro i t
    induction t with
    | zero => intro ht; ext; simp
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ih (by omega), finRotate_apply, add_assoc]
      congr 1
      ext
      have hm : 1 ≤ m := by omega
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
      exact Nat.mod_eq_of_lt ht
  have hsub : Finset.univ.filter (fun u : Fin s → Fin (m + 1) =>
        ¬ ∃ h : (Finset.univ.image u).Nonempty,
          ∑ v, (Finset.univ.image u).inf' h (fun x => d v x) ≤ 2 * k * DoublingMST.mstWeight d) ⊆
      Finset.univ.filter (fun u : Fin s → Fin (m + 1) => ∃ j, ∀ i, u i ∉ A j) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_contra hall
    push Not at hall
    apply hu
    have hS0 : (Finset.univ.image u).Nonempty := by
      obtain ⟨i, _⟩ := hall 0
      exact ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine ⟨hS0, ?_⟩
    have hwin : ∀ i : Fin (m + 1), ∃ j < k, π ((finRotate (m + 1))^[j] i) ∈ Finset.univ.image u := by
      intro i
      obtain ⟨t, ht⟩ := hall i
      rw [hA, Finset.mem_image] at ht
      obtain ⟨c, _, hc⟩ := ht
      refine ⟨c.val, c.isLt, ?_⟩
      have hcast : (Fin.castLE hkn c : Fin (m + 1)) = ⟨c.val, lt_of_lt_of_le c.isLt hkn⟩ := by
        ext; simp
      rw [hiter i c.val (lt_of_lt_of_le c.isLt hkn), ← hcast, hc]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h1 := sample_distance_sum d hd π (Finset.univ.image u) hS0 k hwin
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc _ ≤ (k : ℝ) * MetricTSP.tourCost d π := h1
      _ ≤ (k : ℝ) * (2 * DoublingMST.mstWeight d) := mul_le_mul_of_nonneg_left hTSP hk0
      _ = 2 * k * DoublingMST.mstWeight d := by ring
  have hcount := sample_hits_large_sets (m + 1) s k (Nat.succ_pos m) A hAcard
  rw [Fintype.card_fin] at hcount
  have h2 := Finset.card_le_card hsub
  have h3 : ((Finset.univ.filter (fun u : Fin s → Fin (m + 1) =>
        ¬ ∃ h : (Finset.univ.image u).Nonempty,
          ∑ v, (Finset.univ.image u).inf' h (fun x => d v x) ≤ 2 * k * DoublingMST.mstWeight d)).card : ℝ) ≤
      ((Finset.univ.filter (fun u : Fin s → Fin (m + 1) => ∃ j, ∀ i, u i ∉ A j)).card : ℝ) := by
    exact_mod_cast h2
  refine h3.trans (le_trans (le_of_eq ?_) (hcount.trans (le_of_eq ?_)))
  · congr 2; ext u; simp
  · push_cast; ring_nf
