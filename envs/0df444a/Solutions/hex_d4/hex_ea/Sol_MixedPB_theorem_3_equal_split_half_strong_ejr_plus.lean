-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_half_strong_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:27:16.551859+00:00
-- url     : https://prove2.me/submissions/6232845f-8874-4bcc-9560-2f25da4b6c41

import Theorems.hex_8f.hex_be.Thm_MixedPB_mes_strong_rate_potential
import Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone
import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB.T3HalfStrong

open MixedPB
open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Strong weight for cost satisfaction. -/
noncomputable def w (I : Instance n P) (N' : Finset (Fin n)) (p q : P) : ℝ :=
  I.cost q * min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q))
    (I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p))

theorem w_nonneg (I : Instance n P) (N' : Finset (Fin n)) (p q : P) : 0 ≤ w I N' p q := by
  unfold w
  apply mul_nonneg (I.cost_pos q).le
  apply le_min <;> apply div_nonneg (I.cost_pos _).le <;>
    exact mul_nonneg (Nat.cast_nonneg _) (I.cost_pos _).le

/-- `w(q) = c(q) / max(|N' ∩ N_q|, |N' ∩ N_p|)` in reciprocal form. -/
theorem w_eq (I : Instance n P) (N' : Finset (Fin n)) (p q : P) :
    w I N' p q = I.cost q * min (1 / ((N' ∩ supporters I q).card : ℝ))
      (1 / ((N' ∩ supporters I p).card : ℝ)) := by
  unfold w
  have hq := (I.cost_pos q).ne'
  have hp := (I.cost_pos p).ne'
  congr 2
  · rcases Nat.eq_zero_or_pos (N' ∩ supporters I q).card with h | h
    · simp [h]
    · field_simp
  · rcases Nat.eq_zero_or_pos (N' ∩ supporters I p).card with h | h
    · simp [h]
    · field_simp

theorem vs_eq_sum (I : Instance n P) (f : P → ℝ) (i : Fin n) (S : Finset P) :
    voterSatisfaction I f i S = ∑ q ∈ S ∩ I.approvals i, f q := by
  unfold voterSatisfaction
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem vs_nonneg (I : Instance n P) (f : P → ℝ) (hf : ∀ q, 0 ≤ f q) (i : Fin n) (S : Finset P) :
    0 ≤ voterSatisfaction I f i S := by
  unfold voterSatisfaction
  exact Finset.sum_nonneg fun q _ => by split_ifs <;> simp [hf q]

theorem vs_insert (I : Instance n P) (f : P → ℝ) (i : Fin n) (S : Finset P) (p : P)
    (hp : p ∉ S) :
    voterSatisfaction I f i (insert p S) =
      voterSatisfaction I f i S + (if p ∈ I.approvals i then f p else 0) := by
  unfold voterSatisfaction
  rw [Finset.sum_insert hp, add_comm]

theorem vs_mono (I : Instance n P) (f : P → ℝ) (hf : ∀ q, 0 ≤ f q) (i : Fin n)
    {S T : Finset P} (h : S ⊆ T) :
    voterSatisfaction I f i S ≤ voterSatisfaction I f i T := by
  unfold voterSatisfaction
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => by split_ifs <;> simp [hf q])

/-- Low-support Equal-Split payments of voter `i`, relative to the threshold `k`. -/
noncomputable def low (I : Instance n P) (pre : Finset P) (k : ℕ) (i : Fin n) : ℝ :=
  ∑ q ∈ (pre.filter fun q => (supporters I q).card < k) ∩ I.approvals i,
    I.cost q / ((supporters I q).card : ℝ)

theorem low_nonneg (I : Instance n P) (pre : Finset P) (k : ℕ) (i : Fin n) :
    0 ≤ low I pre k i :=
  Finset.sum_nonneg fun q _ => div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

/-- The total low-support payment is below the cost of any project Greedy rejected whose
support is at least the threshold. -/
theorem low_total_lt (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre : Finset P) (hgreedy : IsGreedyOutcome I v B_G ∅ pre) (k : ℕ) (x : P) (hx : x ∉ pre)
    (hk : k ≤ (supporters I x).card) (N' : Finset (Fin n)) :
    ∑ i ∈ N', low I pre k i < I.cost x := by
  have h := equal_split_low_support_payments_lt_rejected_cost I v B_G ∅ pre hgreedy
    (by simp [costSet]; exact hBG) x hx
  rw [Finset.sdiff_empty] at h
  refine lt_of_le_of_lt ?_ h
  calc ∑ i ∈ N', low I pre k i ≤ ∑ i : Fin n, low I pre k i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => low_nonneg I pre k i)
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold low
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          simp only [Finset.mem_inter, Finset.mem_filter] at hq ⊢
          exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
        · intro q _ _; exact div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

/-- Equal-Split payment of a group member is covered by her strong pre-selection weight plus her
low-support payments. -/
theorem pay_le (I : Instance n P) (pre : Finset P) (N' : Finset (Fin n)) (p : P)
    (hnp : 0 < (N' ∩ supporters I p).card) (i : Fin n) (hi : i ∈ N') :
    equalSplitPayment I pre i ≤ voterSatisfaction I (w I N' p) i pre +
      low I pre (N' ∩ supporters I p).card i := by
  unfold equalSplitPayment low
  rw [vs_eq_sum]
  have hsplit : (pre.filter fun q => (supporters I q).card < (N' ∩ supporters I p).card) ∩
      I.approvals i = (pre ∩ I.approvals i).filter
        fun q => (supporters I q).card < (N' ∩ supporters I p).card := by
    ext q; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  rw [hsplit, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  have hqi : q ∈ I.approvals i := (Finset.mem_inter.1 hq).2
  have hw0 := w_nonneg I N' p q
  split_ifs with hlow
  · linarith
  · push Not at hlow
    rw [add_zero, w_eq]
    have hmem : i ∈ N' ∩ supporters I q := by
      rw [Finset.mem_inter]
      exact ⟨hi, by simp [supporters, hqi]⟩
    have hk1 : 0 < (N' ∩ supporters I q).card := Finset.card_pos.2 ⟨i, hmem⟩
    have hk2 : (N' ∩ supporters I q).card ≤ (supporters I q).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hNq : (0 : ℝ) < (supporters I q).card := by
      exact_mod_cast lt_of_lt_of_le hk1 hk2
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (I.cost_pos q).le
    apply le_min
    · apply one_div_le_one_div_of_le (by exact_mod_cast hk1); exact_mod_cast hk2
    · apply one_div_le_one_div_of_le (by exact_mod_cast hnp); exact_mod_cast hlow

/-- `c - ℓ ≤ min (max 0 X) c` whenever `c - ℓ ≤ X` and `ℓ ≥ 0`. -/
theorem term_ge (X c l : ℝ) (hl : 0 ≤ l) (h : c - l ≤ X) : c - l ≤ min (max 0 X) c :=
  le_min (le_trans h (le_max_right _ _)) (by linarith)

end MixedPB.T3HalfStrong

open MixedPB MixedPB.T3HalfStrong in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ (αE * (1 / 2)) Pstar := by
  intro p hp N' hne
  by_contra hcon
  push Not at hcon
  obtain ⟨L, ⟨hL1, _⟩, hα⟩ := hmin
  obtain ⟨u, hrun, hterm, hch⟩ := hmes
  subst hch
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ : π = equalSplitPayment I pre := hequal
  subst hπ
  have hnp : 0 < (N' ∩ supporters I p).card := Finset.card_pos.2 hne
  have hnpR : (0 : ℝ) < (N' ∩ supporters I p).card := by exact_mod_cast hnp
  have hpre_u : pre ⊆ u.chosen :=
    (mes_run_monotone I I.cost (fun q => (I.cost_pos q).le) _ _ hrun hb0).1
  have hppre : p ∉ pre := fun h => hp (hpre_u h)
  have hnpNp : (N' ∩ supporters I p).card ≤ (supporters I p).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hnR : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hthr : αE * (1 / 2) * I.budget / (n : ℝ) = L / 2 := by
    rw [hα]; have := I.budget_pos; field_simp
  have hS : ∀ i ∈ N', voterSatisfaction I (w I N' p) i (insert p u.chosen) ≤ L / 2 := by
    intro i hi
    have h := hcon i hi
    rw [hthr] at h
    rw [vs_eq_sum]
    exact h
  have hw0 := w_nonneg I N' p
  refine mes_strong_rate_potential I I.cost I.cost_pos pre b hb0 u hrun hterm p hp N' 2
    (by norm_num) ?_ ?_
  · show I.cost p ≤ ∑ i ∈ N' ∩ supporters I p, min (max 0 (b i - 2 *
      (voterSatisfaction I (w I N' p) i u.chosen - voterSatisfaction I (w I N' p) i pre)))
      (2 * w I N' p p)
    have hwp : ((N' ∩ supporters I p).card : ℝ) * w I N' p p = I.cost p := by
      rw [w_eq, min_self]; field_simp
    have hlow := low_total_lt I v B_G hBG pre hgreedy _ p hppre hnpNp (N' ∩ supporters I p)
    calc I.cost p ≤ ∑ i ∈ N' ∩ supporters I p,
          (2 * w I N' p p - low I pre (N' ∩ supporters I p).card i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          nlinarith
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i hi => term_ge _ _ _ (low_nonneg _ _ _ _) ?_
          have hiN : i ∈ N' := (Finset.mem_inter.1 hi).1
          have hip : p ∈ I.approvals i := by
            have := (Finset.mem_inter.1 hi).2; simpa [supporters] using this
          have h1 := hS i hiN
          rw [vs_insert I _ i _ p hp, if_pos hip] at h1
          have h2 := hL1 i
          have h3 := pay_le I pre N' p hnp i hiN
          have h4 := vs_nonneg I (w I N' p) hw0 i pre
          linarith
  · intro q hqu hqpre hneq hA
    show I.cost q ≤ ∑ i ∈ N' ∩ supporters I q, min (max 0 (b i - 2 *
      (voterSatisfaction I (w I N' p) i (u.chosen.erase q) -
        voterSatisfaction I (w I N' p) i pre))) (2 * w I N' p q)
    have hkq : 0 < (N' ∩ supporters I q).card := Finset.card_pos.2 hneq
    have hkqR : (0 : ℝ) < (N' ∩ supporters I q).card := by exact_mod_cast hkq
    have hcq := (I.cost_pos q).ne'
    have hcp := (I.cost_pos p).ne'
    have hA' : 1 / ((N' ∩ supporters I q).card : ℝ) ≤ 1 / ((N' ∩ supporters I p).card : ℝ) := by
      have e1 : I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q) =
          1 / ((N' ∩ supporters I q).card : ℝ) := by field_simp
      have e2 : I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p) =
          1 / ((N' ∩ supporters I p).card : ℝ) := by field_simp
      rw [← e1, ← e2]; exact hA
    have hle : ((N' ∩ supporters I p).card : ℝ) ≤ (N' ∩ supporters I q).card :=
      (one_div_le_one_div hkqR hnpR).1 hA'
    have hleN : (N' ∩ supporters I p).card ≤ (supporters I q).card := by
      have : (N' ∩ supporters I p).card ≤ (N' ∩ supporters I q).card := by exact_mod_cast hle
      exact this.trans (Finset.card_le_card Finset.inter_subset_right)
    have hwq : ((N' ∩ supporters I q).card : ℝ) * w I N' p q = I.cost q := by
      rw [w_eq, min_eq_left hA']; field_simp
    have hlow := low_total_lt I v B_G hBG pre hgreedy _ q hqpre hleN (N' ∩ supporters I q)
    calc I.cost q ≤ ∑ i ∈ N' ∩ supporters I q,
          (2 * w I N' p q - low I pre (N' ∩ supporters I p).card i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          nlinarith
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i hi => term_ge _ _ _ (low_nonneg _ _ _ _) ?_
          have hiN : i ∈ N' := (Finset.mem_inter.1 hi).1
          have hiq : q ∈ I.approvals i := by
            have := (Finset.mem_inter.1 hi).2; simpa [supporters] using this
          have h1 := hS i hiN
          have h1' : voterSatisfaction I (w I N' p) i u.chosen ≤
              voterSatisfaction I (w I N' p) i (insert p u.chosen) :=
            vs_mono I _ hw0 i (Finset.subset_insert _ _)
          have hsplit : voterSatisfaction I (w I N' p) i u.chosen =
              voterSatisfaction I (w I N' p) i (u.chosen.erase q) + w I N' p q := by
            conv_lhs => rw [← Finset.insert_erase hqu]
            rw [vs_insert I _ i _ q (Finset.notMem_erase q _), if_pos hiq]
          have h2 := hL1 i
          have h3 := pay_le I pre N' p hnp i hiN
          have h4 := vs_nonneg I (w I N' p) hw0 i pre
          linarith
