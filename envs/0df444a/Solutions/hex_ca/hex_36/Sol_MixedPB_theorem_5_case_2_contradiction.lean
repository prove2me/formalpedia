-- Prove2me | solution 1 for MixedPB.theorem_5_case_2_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:08:33.282493+00:00
-- url     : https://prove2.me/submissions/3846c64d-3e97-47c3-8631-2fe91efed532

import Theorems.hex_39.hex_f7.Thm_MixedPB_value_based_charge_le_strong_ejr_bound_of_value_le

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀' : Finset P)
    (vstar' α' β' : ℝ) (b' : Fin n → ℝ) (p : P) (hpP : p ∉ P₀')
    (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (hval : ∀ q ∈ P₀', projectValue I μ p ≤ projectValue I μ q)
    (hb0 : ∀ i, 0 ≤ b' i) (hbsum : ∑ i, b' i = α' * I.budget)
    (hend : ∀ i, β' ≤ valueBasedPayment I μ P₀' vstar' i + b' i)
    (hp : α' * I.budget < I.cost p)
    (hviol : ∀ i ∈ N', voterSatisfaction I (fun q => μ q *
        min (I.cost q / ((N' ∩ supporters I q).card * μ q))
          (I.cost p / ((N' ∩ supporters I p).card * μ p))) i (insert p P₀') ≤ β') :
    False := by
  set ν : P → ℝ := fun q => μ q * min (I.cost q / ((N' ∩ supporters I q).card * μ q))
    (I.cost p / ((N' ∩ supporters I p).card * μ p)) with hν
  set k : ℝ := ((N' ∩ supporters I p).card : ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast hne.card_pos
  have hνp : ν p * k = I.cost p := by
    simp only [hν, min_self, hk]
    have := hμ p
    field_simp
  -- each member of `N' ∩ N_p` holds at least `ν p` of MES budget
  have hbi : ∀ i ∈ N' ∩ supporters I p, ν p ≤ b' i := by
    intro i hi
    obtain ⟨hiN', hip⟩ := Finset.mem_inter.1 hi
    have hpi : p ∈ I.approvals i := by simpa [supporters] using hip
    have hpay : valueBasedPayment I μ P₀' vstar' i ≤ voterSatisfaction I ν i P₀' := by
      have hsat : voterSatisfaction I ν i P₀' = ∑ q ∈ P₀' ∩ I.approvals i, ν q := by
        unfold voterSatisfaction
        rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
      rw [hsat]
      unfold valueBasedPayment
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqP, hqi⟩ := Finset.mem_inter.1 hq
      have hiq : i ∈ supporters I q := by simp [supporters, hqi]
      exact MixedPB.value_based_charge_le_strong_ejr_bound_of_value_le I μ hμ vstar' p q
        ((hval q hqP).trans (le_max_left _ _)) N' ⟨i, Finset.mem_inter.2 ⟨hiN', hiq⟩⟩ hne
    have hins : voterSatisfaction I ν i (insert p P₀') = ν p + voterSatisfaction I ν i P₀' := by
      unfold voterSatisfaction
      rw [Finset.sum_insert hpP, if_pos hpi]
    have h1 := hviol i hiN'
    have h2 := hend i
    rw [hins] at h1
    linarith
  have h1 : k * ν p ≤ ∑ i ∈ N' ∩ supporters I p, b' i := by
    have := Finset.card_nsmul_le_sum (N' ∩ supporters I p) b' (ν p) hbi
    simpa [nsmul_eq_mul, hk] using this
  have h2 : ∑ i ∈ N' ∩ supporters I p, b' i ≤ ∑ i, b' i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hb0 i
  linarith
