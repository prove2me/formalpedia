-- Prove2me | solution 1 for InterdepSOS.KHL.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:58:35.243236+00:00
-- url     : https://prove2.me/submissions/927890cc-ed55-49f2-adcb-57c9c13adf8d

import Mathlib
import Definitions.hex_d1.hex_6a.Def_InterdepSOS_KHL_Setting
import Definitions.hex_81.hex_12.Def_InterdepSOS_KHL_Mechanisms

namespace P1SOS
open InterdepSOS.KHL Finset

variable {n : ℕ}

lemma keepOn_grid {k : ℕ} {s : Signal n} (hs : InGrid k s) (hk : 0 < k) (A : Finset (Fin n)) :
    InGrid k (keepOn A s) := by
  intro j; unfold keepOn; split_ifs
  · exact hs j
  · exact hk

lemma keepOn_insert (s : Signal n) (A : Finset (Fin n)) (j : Fin n) :
    keepOn (insert j A) s = Function.update (keepOn A s) j (0 + s j) := by
  funext l; unfold keepOn
  by_cases hl : l = j
  · subst hl; simp
  · rw [Function.update_of_ne hl]; simp [hl]

lemma keepOn_notin (s : Signal n) (A : Finset (Fin n)) {j : Fin n} (hj : j ∉ A) :
    keepOn A s = Function.update (keepOn A s) j 0 := by
  funext l; unfold keepOn
  by_cases hl : l = j
  · subst hl; simp [hj]
  · rw [Function.update_of_ne hl]

/-- submodularity of `A ↦ w (keepOn A s)` -/
lemma submod {k : ℕ} {w : Signal n → ℝ} (hw : IsSOS k w) {s : Signal n} (hs : InGrid k s)
    (hk : 0 < k) {A A' : Finset (Fin n)} (hAA : A ⊆ A') {j : Fin n} (hj : j ∉ A') :
    w (keepOn (insert j A') s) - w (keepOn A' s) ≤ w (keepOn (insert j A) s) - w (keepOn A s) := by
  have hjA : j ∉ A := fun h => hj (hAA h)
  have := hw j 0 (s j) (keepOn A' s) (keepOn A s) (keepOn_grid hs hk _) (keepOn_grid hs hk _)
    (by simpa using hs j) (by
      intro l _; unfold keepOn
      by_cases h : l ∈ A
      · simp [h, hAA h]
      · simp [h])
  rw [← keepOn_insert, ← keepOn_insert] at this
  rw [← keepOn_notin s A' hj, ← keepOn_notin s A hjA] at this
  exact this

lemma pair_ineq {k : ℕ} {w : Signal n → ℝ} (hw : IsSOS k w) {s : Signal n} (hs : InGrid k s)
    (hk : 0 < k) (A : Finset (Fin n)) :
    ∀ D : Finset (Fin n), Disjoint A D →
      w (keepOn (A ∪ D) s) + w (keepOn ∅ s) ≤ w (keepOn A s) + w (keepOn D s) := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert j D hjD ih =>
    intro hdisj
    have hjA : j ∉ A := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self j D)
    have ih := ih (Finset.disjoint_of_subset_right (Finset.subset_insert j D) hdisj)
    have h1 := submod hw hs hk (A := D) (A' := A ∪ D) (j := j) Finset.subset_union_right
      (by simp [hjA, hjD])
    rw [Finset.union_insert]
    linarith

end P1SOS

open InterdepSOS.KHL Finset P1SOS in
theorem solution {n m : ℕ} (k : ℕ) (v : Valuation n m)
    (hv : IsCombValuation k v) (hsos : ∀ i T, IsSOS k (v i T))
    (rsSel : Finset (Fin n) → Signal n → Allocation n m) (hrs : IsRSSelector k v rsSel)
    (s : Signal n) (hs : InGrid k s) (T : Allocation n m) (hT : IsAllocOn Finset.univ T) :
    other v T s ≤ 4 * rsAvg v rsSel s := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [other, rsAvg, InterdepSOS.RSV.avgB, welfare]
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hs ⟨0, hn⟩)
  -- per-agent lower bound
  set g : Fin n → Finset (Fin n) → ℝ := fun i A => v i (T i) (keepOn A s) with hg
  have hU : ∀ i : Fin n, keepOn (univ.erase i) s = Function.update s i 0 := by
    intro i; funext j; unfold keepOn
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hgnn : ∀ i A, 0 ≤ g i A := fun i A => hv.1 i _ _ (keepOn_grid hs hk A)
  have hagent : ∀ i : Fin n,
      (2 ^ n : ℝ) * g i (univ.erase i) ≤
        4 * ∑ B : Finset (Fin n), if i ∈ B then g i Bᶜ else 0 := by
    intro i
    set U := univ.erase i with hUdef
    have huniv : (univ : Finset (Finset (Fin n))) = (insert i U).powerset := by
      rw [hUdef, Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ]
    have hiU : i ∉ U := Finset.notMem_erase i _
    rw [huniv, Finset.sum_powerset_insert hiU]
    have h0 : ∑ t ∈ U.powerset, (if i ∈ t then g i tᶜ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      rw [if_neg]; intro h; exact hiU (Finset.mem_powerset.mp ht h)
    rw [h0, zero_add]
    have hc : ∀ t ∈ U.powerset, (insert i t)ᶜ = U \ t := by
      intro t _; ext j; simp [hUdef]
    rw [Finset.sum_congr rfl (fun t ht => by rw [if_pos (Finset.mem_insert_self i t), hc t ht])]
    -- complement symmetry
    have hsym : ∑ t ∈ U.powerset, g i (U \ t) = ∑ t ∈ U.powerset, g i t := by
      apply Finset.sum_nbij' (fun t => U \ t) (fun t => U \ t)
      · intro t _; simp
      · intro t _; simp
      · intro t ht; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (by simpa using ht))
      · intro t ht; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (by simpa using ht))
      · intro t _; simp [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ‹_›)]
    have hpair : ∀ t ∈ U.powerset, g i U ≤ g i t + g i (U \ t) := by
      intro t ht
      have htU := Finset.mem_powerset.mp ht
      have := pair_ineq (hsos i (T i)) hs hk t (U \ t) Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset htU] at this
      have := hgnn i ∅
      simp only [hg] at *
      linarith
    have hsum := Finset.sum_le_sum hpair
    rw [Finset.sum_add_distrib, hsym, Finset.sum_const, Finset.card_powerset, hUdef,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [hsym]
    have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]; push_cast at hsum
    nlinarith
  -- per-B lower bound for the welfare
  have hB : ∀ B : Finset (Fin n),
      (∑ i, if i ∈ B then g i Bᶜ else 0) ≤ welfare v (rsAlloc rsSel B s) s := by
    intro B
    obtain ⟨hall, hopt⟩ := hrs B s hs
    set R := rsAlloc rsSel B s
    set T' : Allocation n m := fun i => if i ∈ B then T i else ∅
    have hT' : IsAllocOn B T' := by
      refine ⟨fun i j hij => ?_, fun i hi => by simp [T', hi]⟩
      simp only [T']
      split_ifs
      · exact hT.1 hij
      all_goals simp
    have h1 := hopt T' hT'
    have e1 : ∑ i ∈ B, v i (T' i) (keepOn Bᶜ s) = ∑ i, if i ∈ B then g i Bᶜ else 0 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr (by ext; simp)
      intro i hi
      have hiB : i ∈ B := by simpa using hi
      simp only [T', hg, if_pos hiB]
    have hmono : ∀ i ∈ B, v i (R i) (keepOn Bᶜ s) ≤ v i (R i) s := by
      intro i _
      by_cases hne : (R i).Nonempty
      · apply hv.2.2.1 i (R i) hne _ _ (keepOn_grid hs hk _) hs
        intro j; unfold keepOn; split_ifs <;> simp
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, hv.2.1 i _ (keepOn_grid hs hk _), hv.2.1 i _ hs]
    have h2 := Finset.sum_le_sum hmono
    have h3 : ∑ i ∈ B, v i (R i) s ≤ welfare v R s := by
      unfold welfare
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun i _ _ => hv.1 i _ s hs)
    rw [← e1]
    have e2 : ∑ i ∈ B, v i (T' i) (keepOn Bᶜ s) = ∑ i ∈ B, v i (T' i) (keepOn Bᶜ s) := rfl
    linarith
  -- assemble
  unfold other rsAvg InterdepSOS.RSV.avgB
  have hsumB := Finset.sum_le_sum (fun B (_ : B ∈ (univ : Finset (Finset (Fin n)))) => hB B)
  rw [Finset.sum_comm] at hsumB
  have hag := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => hagent i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hag
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hoth : ∑ i, v i (T i) (Function.update s i 0) = ∑ i, g i (univ.erase i) := by
    apply Finset.sum_congr rfl; intro i _; simp [hg, hU]
  rw [hoth]
  rw [show 4 * ((2 ^ n : ℝ)⁻¹ * ∑ B : Finset (Fin n), welfare v (rsAlloc rsSel B s) s) =
    (2 ^ n : ℝ)⁻¹ * (4 * ∑ B : Finset (Fin n), welfare v (rsAlloc rsSel B s) s) by ring]
  rw [le_inv_mul_iff₀ hpos]
  linarith
