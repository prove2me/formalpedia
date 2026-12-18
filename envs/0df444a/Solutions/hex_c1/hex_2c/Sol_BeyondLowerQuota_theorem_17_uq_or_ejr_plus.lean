-- Prove2me | solution 1 for BeyondLowerQuota.theorem_17_uq_or_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:35:15.938587+00:00
-- url     : https://prove2.me/submissions/c9f9bcee-6823-49a8-8381-1824b4b9c95f

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms
namespace BLQ_T17
open BeyondLowerQuota
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
lemma ws_succ (w : ℕ → ℝ) (t : ℕ) : weightScore w (t+1) = weightScore w t + w (t+1) := by
  unfold weightScore
  rw [Finset.sum_Icc_succ_top (by omega)]
lemma w_anti (w : ℕ → ℝ) (hw : IsWeightFunction w) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    w b ≤ w a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (hw.2 b (by omega)).trans ih
lemma mem_supp (E : Election V C) (c : C) (i : V) : i ∈ E.supporters c ↔ c ∈ E.A i := by
  simp [Election.supporters]
lemma sat_swap (E : Election V C) {W : Finset C} {c d : C} (hc : c ∈ W) (hd : d ∉ W) (i : V) :
    E.sat ((insert d W).erase c) i + (if c ∈ E.A i then 1 else 0) =
      E.sat W i + (if d ∈ E.A i then 1 else 0) := by
  unfold Election.sat
  rw [Finset.inter_erase]
  have hdW : d ∉ E.A i ∩ W := fun h => hd (Finset.mem_inter.1 h).2
  have hcd : c ≠ d := fun h => hd (h ▸ hc)
  by_cases hcA : c ∈ E.A i <;> by_cases hdA : d ∈ E.A i
  · rw [Finset.inter_insert_of_mem hdA,
      Finset.card_erase_of_mem (by simp [hcA, hc]), Finset.card_insert_of_notMem hdW]
    simp [hcA, hdA]
  · rw [Finset.inter_insert_of_notMem hdA, Finset.card_erase_of_mem (by simp [hcA, hc])]
    have : 0 < (E.A i ∩ W).card := Finset.card_pos.2 ⟨c, by simp [hcA, hc]⟩
    simp [hcA, hdA]; omega
  · rw [Finset.inter_insert_of_mem hdA, Finset.erase_eq_of_notMem (by simp [hcA, hcd]),
      Finset.card_insert_of_notMem hdW]
    simp [hcA, hdA]
  · rw [Finset.inter_insert_of_notMem hdA, Finset.erase_eq_of_notMem (by simp [hcA])]
    simp [hcA, hdA]
theorem main (w : ℕ → ℝ) (hw : IsWeightFunction w)
    (hpos : ∀ i : ℕ, 1 ≤ i → 0 < w i)
    (hα : ∃ α : ℝ, 0 < α ∧
      ((∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 < α / w i ∧ α / w i ≤ i) ∨
        (∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 ≤ α / w i ∧ α / w i < i)))
    (E : Election V C) : ∀ W ∈ E.thieleRule w, E.UQ W ∨ E.EJRPlus W := by
  intro W hW
  have hW1 : W ∈ E.thieleStage (fun _ => w) 1 := hW 0 (by norm_num)
  simp only [Election.thieleStage, argmaxOn, Set.mem_ofPred_eq, Election.sizeKCommittees] at hW1
  obtain ⟨hWk, hmax⟩ := hW1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hUQ, hEJR⟩ := hcon
  simp only [Election.UQ, not_forall, not_not] at hUQ
  obtain ⟨c, hc⟩ := hUQ
  simp only [Election.EJRPlus, not_forall, not_not] at hEJR
  obtain ⟨d, N', hd⟩ := hEJR
  obtain ⟨hcW, hcsat⟩ := hc
  obtain ⟨hdW, hN'sub, hN'ne, hN'sat⟩ := hd
  set W' := (insert d W).erase c with hW'
  have hcd : c ≠ d := fun h => hdW (h ▸ hcW)
  have hW'card : W'.card = E.k := by
    rw [hW', Finset.card_erase_of_mem (by simp [hcW]), Finset.card_insert_of_notMem hdW, hWk]
    simp
  have hle := hmax W' hW'card
  set s : V → ℕ := fun i => E.sat W i with hs
  let g : V → ℝ := fun i => (if i ∈ N' then w (s i + 1) else 0) -
      (if i ∈ E.supporters c then w (s i) else 0)
  have hper : ∀ i, g i ≤ weightScore w (E.sat W' i) - weightScore w (E.sat W i) := by
    intro i
    have hsw : E.sat W' i + (if c ∈ E.A i then 1 else 0) =
        E.sat W i + (if d ∈ E.A i then 1 else 0) := sat_swap E hcW hdW i
    have hspc := mem_supp E c i
    have hNd : i ∈ N' → d ∈ E.A i := fun h => (mem_supp E d i).1 (hN'sub h)
    by_cases hcA : c ∈ E.A i <;> by_cases hdA : d ∈ E.A i
    · rw [if_pos hcA, if_pos hdA] at hsw
      have h1 : E.sat W' i = E.sat W i := by omega
      have hs1 : 1 ≤ s i := Finset.card_pos.2 ⟨c, by simp [hcA, hcW]⟩
      rw [h1]
      simp only [g, hspc.2 hcA, if_true]
      have := hw.2 (s i) hs1
      have := hw.1 (s i) hs1
      have := hw.1 (s i + 1) (by omega)
      split_ifs <;> linarith
    · rw [if_pos hcA, if_neg hdA] at hsw
      have hiN : i ∉ N' := fun h => hdA (hNd h)
      have h1 : E.sat W i = E.sat W' i + 1 := by omega
      simp only [g, hiN, hspc.2 hcA, if_true, if_false]
      rw [h1, ws_succ]
      show 0 - w (E.sat W i) ≤ _
      rw [h1]; ring_nf; rfl
    · rw [if_neg hcA, if_pos hdA] at hsw
      have h1 : E.sat W' i = E.sat W i + 1 := by omega
      have hni : i ∉ E.supporters c := fun h => hcA (hspc.1 h)
      simp only [g, hni, if_false]
      rw [h1, ws_succ]
      have := hw.1 (s i + 1) (by omega)
      split_ifs <;> simp [s] <;> linarith
    · rw [if_neg hcA, if_neg hdA] at hsw
      have hiN : i ∉ N' := fun h => hdA (hNd h)
      have hni : i ∉ E.supporters c := fun h => hcA (hspc.1 h)
      have h1 : E.sat W' i = E.sat W i := by omega
      simp only [g, hiN, hni, if_false, h1]; simp
  have hsum : ∑ i, g i ≤ E.thieleScore w W' - E.thieleScore w W := by
    unfold Election.thieleScore
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => hper i)
  have hgsum : ∑ i, g i = ∑ i ∈ N', w (s i + 1) - ∑ i ∈ E.supporters c, w (s i) := by
    simp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter]
  obtain ⟨i0, hi0⟩ := hN'ne
  have hfl1 : (1 : ℤ) ≤ ⌊E.quota N'⌋ := by
    have := hN'sat i0 hi0; omega
  set F : ℕ := (⌊E.quota N'⌋).toNat with hF
  have hFz : (F : ℤ) = ⌊E.quota N'⌋ := Int.toNat_of_nonneg (by omega)
  have hF1 : 1 ≤ F := by omega
  have hFq : (F : ℝ) ≤ E.quota N' := by
    have := Int.floor_le (E.quota N')
    rw [← hFz] at this; exact_mod_cast this
  obtain ⟨j0, hj0⟩ := E.supported c
  have hj0s : j0 ∈ E.supporters c := (mem_supp E c j0).2 hj0
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨j0⟩
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hkR : (0 : ℝ) < E.k := by exact_mod_cast E.one_le_k
  have hbpos : 0 < (E.supporters c).card := Finset.card_pos.2 ⟨j0, hj0s⟩
  have hqc_pos : 0 < E.candQuota c := by
    unfold Election.candQuota Election.quota
    have : (0 : ℝ) < (E.supporters c).card := by exact_mod_cast hbpos
    positivity
  have hce1 : (1 : ℤ) ≤ ⌈E.candQuota c⌉ := Int.one_le_ceil_iff.2 hqc_pos
  set G : ℕ := (⌈E.candQuota c⌉).toNat + 1 with hG
  have hGz : ((G : ℤ) - 1) = ⌈E.candQuota c⌉ := by
    rw [hG]; push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  have hG1 : 1 ≤ G := by omega
  have hGq : E.candQuota c ≤ (G : ℝ) - 1 := by
    have := Int.le_ceil (E.candQuota c)
    have h2 : ((G : ℝ) - 1) = ((⌈E.candQuota c⌉ : ℤ) : ℝ) := by
      rw [← hGz]; push_cast; ring
    rw [h2]; exact this
  have hS1 : (N'.card : ℝ) * w F ≤ ∑ i ∈ N', w (s i + 1) := by
    have := Finset.card_nsmul_le_sum N' (fun i => w (s i + 1)) (w F) (by
      intro i hi
      apply w_anti w hw (by omega)
      have := hN'sat i hi
      simp only [s]; omega)
    simpa [nsmul_eq_mul] using this
  have hS2 : ∑ i ∈ E.supporters c, w (s i) ≤ ((E.supporters c).card : ℝ) * w G := by
    have := Finset.sum_le_card_nsmul (E.supporters c) (fun i => w (s i)) (w G) (by
      intro i hi
      apply w_anti w hw hG1
      have := hcsat i hi
      simp only [s]; omega)
    simpa [nsmul_eq_mul] using this
  have hqN : E.quota N' * Fintype.card V = E.k * N'.card := by
    unfold Election.quota; field_simp
  have hqc : E.candQuota c * Fintype.card V = E.k * (E.supporters c).card := by
    unfold Election.candQuota Election.quota; field_simp
  obtain ⟨α, hα0, hcase⟩ := hα
  have hwF := hpos F hF1
  have hwG := hpos G hG1
  have key : (N'.card : ℝ) * w F > ((E.supporters c).card : ℝ) * w G := by
    have hA : E.k * ((N'.card : ℝ) * w F) ≥ Fintype.card V * (F * w F) := by
      have : (F : ℝ) * w F ≤ E.quota N' * w F := mul_le_mul_of_nonneg_right hFq hwF.le
      nlinarith
    have hB : E.k * (((E.supporters c).card : ℝ) * w G) ≤ Fintype.card V * (((G:ℝ) - 1) * w G) := by
      have : E.candQuota c * w G ≤ ((G : ℝ) - 1) * w G := mul_le_mul_of_nonneg_right hGq hwG.le
      nlinarith
    rcases hcase with h | h
    · have h1 : α ≤ F * w F := by
        have := (h F hF1).2; rwa [div_le_iff₀ hwF] at this
      have h2 : ((G:ℝ) - 1) * w G < α := by
        have := (h G hG1).1; rwa [lt_div_iff₀ hwG] at this
      have : E.k * ((N'.card : ℝ) * w F) > E.k * (((E.supporters c).card : ℝ) * w G) := by
        nlinarith
      exact lt_of_mul_lt_mul_left this hkR.le
    · have h1 : α < F * w F := by
        have := (h F hF1).2; rwa [div_lt_iff₀ hwF] at this
      have h2 : ((G:ℝ) - 1) * w G ≤ α := by
        have := (h G hG1).1; rwa [le_div_iff₀ hwG] at this
      have : E.k * ((N'.card : ℝ) * w F) > E.k * (((E.supporters c).card : ℝ) * w G) := by
        nlinarith
      exact lt_of_mul_lt_mul_left this hkR.le
  linarith
end BLQ_T17
open BeyondLowerQuota
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (w : ℕ → ℝ) (hw : IsWeightFunction w)
    (hpos : ∀ i : ℕ, 1 ≤ i → 0 < w i)
    (hα : ∃ α : ℝ, 0 < α ∧
      ((∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 < α / w i ∧ α / w i ≤ i) ∨
        (∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 ≤ α / w i ∧ α / w i < i)))
    (E : Election V C) : ∀ W ∈ E.thieleRule w, E.UQ W ∨ E.EJRPlus W :=
  BLQ_T17.main w hw hpos hα E
