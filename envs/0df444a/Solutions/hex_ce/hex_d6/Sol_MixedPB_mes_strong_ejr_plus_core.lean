-- Prove2me | solution 1 for MixedPB.mes_strong_ejr_plus_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:00:13.324591+00:00
-- url     : https://prove2.me/submissions/51bbc1cb-40e4-408b-a8ba-cca433099b5a

import Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone
import Theorems.hex_4f.hex_31.Thm_MixedPB_least_mes_rate_le_of_group_funds
import Theorems.hex_8e.hex_2a.Thm_MixedPB_mes_run_split_at_first_over_cap

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (hviol : ∀ i ∈ N', voterSatisfaction I (fun q => μ q *
        min (I.cost q / ((N' ∩ supporters I q).card * μ q))
          (I.cost p / ((N' ∩ supporters I p).card * μ p))) i (insert p (u.chosen \ P₀)) ≤ b i) :
    False := by
  set A : P → ℝ := fun q => I.cost q / ((N' ∩ supporters I q).card * μ q) with hA
  set m : P → ℝ := fun q => min (A q) (A p) with hm
  set ν : P → ℝ := fun q => μ q * m q with hν
  have hμ0 : ∀ q, 0 ≤ μ q := fun q => (hμ q).le
  have hA0 : ∀ q, 0 ≤ A q := fun q =>
    div_nonneg (I.cost_pos q).le (mul_nonneg (Nat.cast_nonneg _) (hμ0 q))
  have hm0 : ∀ q, 0 ≤ m q := fun q => le_min (hA0 q) (hA0 p)
  have hν0 : ∀ q, 0 ≤ ν q := fun q => mul_nonneg (hμ0 q) (hm0 q)
  -- ν on a project whose cap is its own equal share
  have hνA : ∀ q, (N' ∩ supporters I q).Nonempty → m q = A q →
      ν q * ((N' ∩ supporters I q).card : ℝ) = I.cost q := by
    intro q hq hmq
    have hk : (0 : ℝ) < (N' ∩ supporters I q).card := by exact_mod_cast hq.card_pos
    simp only [hν, hmq, hA]
    have := hμ q
    field_simp
  have hvS_mono : ∀ (i : Fin n) (S T : Finset P), S ⊆ T →
      voterSatisfaction I ν i S ≤ voterSatisfaction I ν i T := by
    intro i S T hST
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun q _ _ => by split_ifs <;> simp [hν0 q]
  -- the key estimate: before `qh` is chosen, each `i ∈ N' ∩ N_qh` still holds `ν qh`
  have hkey : ∀ (r : Fin n → ℝ) (X : Finset P), P₀ ⊆ X → X ⊆ u.chosen →
      (∀ i ∈ N', b i - r i ≤ voterSatisfaction I ν i X - voterSatisfaction I ν i P₀) →
      ∀ qh, qh ∉ X → qh ∈ insert p (u.chosen \ P₀) →
        ∀ i ∈ N' ∩ supporters I qh, ν qh ≤ r i := by
    intro r X hPX hXu hr qh hqhX hqh i hi
    obtain ⟨hiN', hiq⟩ := Finset.mem_inter.1 hi
    have hqi : qh ∈ I.approvals i := by simpa [supporters] using hiq
    have hsub : insert qh (X \ P₀) ⊆ insert p (u.chosen \ P₀) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hqh
      · obtain ⟨hxX, hxP⟩ := Finset.mem_sdiff.1 hx
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hXu hxX, hxP⟩)
    have h1 := hvS_mono i _ _ hsub
    have hnot : qh ∉ X \ P₀ := fun h => hqhX (Finset.mem_sdiff.1 h).1
    have h2 : voterSatisfaction I ν i (insert qh (X \ P₀)) =
        ν qh + (voterSatisfaction I ν i X - voterSatisfaction I ν i P₀) := by
      have hsd : voterSatisfaction I ν i (X \ P₀) =
          voterSatisfaction I ν i X - voterSatisfaction I ν i P₀ := by
        unfold voterSatisfaction
        rw [Finset.sum_sdiff_eq_sub hPX]
      unfold voterSatisfaction at hsd ⊢
      rw [Finset.sum_insert hnot, if_pos hqi, hsd]
    have h3 := hviol i hiN'
    have h4 := hr i hiN'
    simp only [hν, hm, hA] at h1 h2 h3 h4 ⊢
    linarith
  -- a group holding `ν qh = c(qh)/k` each covers `c(qh)`
  have hcover : ∀ (r : Fin n → ℝ), (∀ i, 0 ≤ r i) → ∀ qh, (N' ∩ supporters I qh).Nonempty →
      m qh = A qh → (∀ i ∈ N' ∩ supporters I qh, ν qh ≤ r i) →
      I.cost qh ≤ ∑ i ∈ supporters I qh, r i := by
    intro r hr0 qh hq hmq hr
    have h1 := Finset.card_nsmul_le_sum (N' ∩ supporters I qh) r (ν qh) hr
    rw [nsmul_eq_mul, mul_comm, hνA qh hq hmq] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun i _ _ => hr0 i)
  have hmp : m p = A p := by simp [hm]
  obtain ⟨hP₀u, -, hu0⟩ := MixedPB.mes_run_monotone I μ hμ0 _ u hrun hb0
  rcases MixedPB.mes_run_split_at_first_over_cap I μ hμ0 N' m _ u hrun with hall |
    ⟨t, q, ρ, hst, htu, hsel, hrel, hlt, hsp⟩
  · have hfund := hkey u.remaining u.chosen hP₀u subset_rfl hall p hp
      (Finset.mem_insert_self _ _)
    have := hcover u.remaining hu0 p hne hmp hfund
    exact absurd (hterm p hp) (not_lt.2 this)
  · obtain ⟨hP₀t, -, ht0⟩ := MixedPB.mes_run_monotone I μ hμ0 _ t hst hb0
    have hnext0 : ∀ i, 0 ≤ (mesNext I μ t q ρ).remaining i := by
      intro i
      simp only [mesNext]
      split_ifs
      · have := min_le_left (t.remaining i) (ρ * μ q); linarith
      · exact ht0 i
    obtain ⟨hnu, -, -⟩ := MixedPB.mes_run_monotone I μ hμ0 _ u htu hnext0
    have hqu : q ∈ u.chosen := hnu (by simp [mesNext])
    have hqt : q ∉ t.chosen := hsel.1.1
    have htu' : t.chosen ⊆ u.chosen := fun x hx => hnu (by simp [mesNext, hx])
    -- the project with the smaller equal-share price
    have hfinish : ∀ qh, qh ∉ t.chosen → qh ∈ insert p (u.chosen \ P₀) →
        (N' ∩ supporters I qh).Nonempty → m qh = A qh → A qh ≤ m q → False := by
      intro qh hqht hqh hne' hmq hAq
      have hfund := hkey t.remaining t.chosen hP₀t htu' hsp qh hqht hqh
      have hfund' : ∀ i ∈ N' ∩ supporters I qh, A qh * μ qh ≤ t.remaining i := by
        intro i hi
        have := hfund i hi
        simp only [hν, hmq] at this
        linarith
      have hk : (0 : ℝ) < (N' ∩ supporters I qh).card := by exact_mod_cast hne'.card_pos
      have hcostq : I.cost qh ≤ ((N' ∩ supporters I qh).card : ℝ) * (A qh * μ qh) := by
        have := hνA qh hne' hmq
        simp only [hν, hmq] at this
        linarith
      obtain ⟨σ, hσ, hσle⟩ := MixedPB.least_mes_rate_le_of_group_funds I μ t qh (hμ0 qh) ht0
        (N' ∩ supporters I qh) Finset.inter_subset_right (A qh) (hA0 qh) hfund' hcostq
      have hpurch : MESPurchasable I t qh := ⟨hqht, hcover t.remaining ht0 qh hne' hmq hfund⟩
      have := hsel.2.2 qh σ hpurch hσ
      linarith
    by_cases hcmp : A q ≤ A p
    · have hmq : m q = A q := by simp [hm, min_eq_left hcmp]
      have hqP₀ : q ∉ P₀ := fun h => hqt (hP₀t h)
      exact hfinish q hqt (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hqu, hqP₀⟩)) hrel hmq
        hmq.symm.le
    · have hmq : m q = A p := by simp [hm, min_eq_right (le_of_lt (not_le.1 hcmp))]
      exact hfinish p (fun h => hp (htu' h)) (Finset.mem_insert_self _ _) hne hmp hmq.symm.le
