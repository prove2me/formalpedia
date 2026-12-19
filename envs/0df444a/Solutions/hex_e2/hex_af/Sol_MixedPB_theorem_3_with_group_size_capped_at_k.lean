-- Prove2me | solution 1 for MixedPB.theorem_3_with_group_size_capped_at_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:22:00.532883+00:00
-- url     : https://prove2.me/submissions/6862a7b6-285e-4c1b-b720-0e0b9fcc1251

import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.T3Min

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem vs_eq (I : Instance n P) (i : Fin n) (S : Finset P) :
    voterSatisfaction I I.cost i S = costSatisfaction I i S := by
  unfold voterSatisfaction costSatisfaction costSet
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- Low-support Equal-Split payment of voter `i`, relative to project `p`. -/
noncomputable def low (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) : ℝ :=
  ∑ q ∈ (pre.filter fun q => (supporters I q).card < (supporters I p).card) ∩ I.approvals i,
    I.cost q / ((supporters I q).card : ℝ)

theorem low_nonneg (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) :
    0 ≤ low I pre p i :=
  Finset.sum_nonneg fun q _ => div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

/-- For a group size `g ≤ |N_p|`: `g π_i ≤ c(A_i ∩ P₀) + g · low_i`. -/
theorem pay_bound (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) (g : ℕ)
    (hg : g ≤ (supporters I p).card) :
    (g : ℝ) * equalSplitPayment I pre i ≤
      costSet I (pre ∩ I.approvals i) + (g : ℝ) * low I pre p i := by
  have hlow : low I pre p i = ∑ q ∈ pre ∩ I.approvals i,
      (if (supporters I q).card < (supporters I p).card then
        I.cost q / ((supporters I q).card : ℝ) else 0) := by
    unfold low
    rw [← Finset.sum_filter]
    congr 1
    ext q; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  rw [hlow]
  unfold equalSplitPayment costSet
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hc := (I.cost_pos q).le
  set m := (supporters I q).card with hm
  by_cases hlt : m < (supporters I p).card
  · rw [if_pos hlt]; linarith
  · rw [if_neg hlt, mul_zero, add_zero]
    have hgm : g ≤ m := by omega
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have : g = 0 := by omega
      subst this; simp [hc]
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hpos
      have hgm' : (g : ℝ) ≤ m := by exact_mod_cast hgm
      rw [mul_div_assoc', div_le_iff₀ hmpos]
      nlinarith

/-- For `1 ≤ g ≤ |N_p|`: `g π_i ≤ c(A_i ∩ P₀) + (g - 1) low_i`. -/
theorem pay_bound2 (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) (g : ℕ)
    (hg1 : 1 ≤ g) (hg : g ≤ (supporters I p).card) :
    (g : ℝ) * equalSplitPayment I pre i ≤
      costSet I (pre ∩ I.approvals i) + ((g : ℝ) - 1) * low I pre p i := by
  have hlow : low I pre p i = ∑ q ∈ pre ∩ I.approvals i,
      (if (supporters I q).card < (supporters I p).card then
        I.cost q / ((supporters I q).card : ℝ) else 0) := by
    unfold low
    rw [← Finset.sum_filter]
    congr 1
    ext q; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  rw [hlow]
  unfold equalSplitPayment costSet
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hc := (I.cost_pos q).le
  have hg1R : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  set m := (supporters I q).card with hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · have : (m : ℝ) = 0 := by exact_mod_cast h0
    rw [this, div_zero, mul_zero]
    split_ifs <;> nlinarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have hcm : I.cost q / m ≤ I.cost q := div_le_self hc hm1
  have hcm0 : 0 ≤ I.cost q / m := div_nonneg hc hmpos.le
  by_cases hgm : g ≤ m
  · have hgm' : (g : ℝ) ≤ m := by exact_mod_cast hgm
    have : (g : ℝ) * (I.cost q / m) ≤ I.cost q := by
      rw [mul_div_assoc', div_le_iff₀ hmpos]; nlinarith
    split_ifs <;> nlinarith
  · have hlt : m < (supporters I p).card := by omega
    rw [if_pos hlt]
    nlinarith

end MixedPB.T3Min

open MixedPB MixedPB.T3Min in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k) :
    ∃ i ∈ N', αE * ((min N'.card k : ℕ) : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by
  obtain ⟨L, ⟨hL1, ⟨j, hj⟩⟩, hαE⟩ := hmin
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hthr : αE * ((min N'.card k : ℕ) : ℝ) * I.budget / (n : ℝ) =
      ((min N'.card k : ℕ) : ℝ) * L := by
    rw [hαE]; field_simp
  rw [hthr]
  set g := N'.card with hg
  have hgpos : 0 < g := Finset.card_pos.2 hne
  have hQne : Q.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨x, hxQ, hxmin⟩ := Finset.exists_min_image Q I.cost hQne
  have hcQ : (k : ℝ) * I.cost x ≤ costSet I Q := by
    have := Finset.card_nsmul_le_sum Q I.cost (I.cost x) hxmin
    rw [hQc, nsmul_eq_mul] at this
    exact this
  have hx := hQ hxQ
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter] at hx
  have hN'p : N' ⊆ supporters I x := fun i hi => by
    simp [supporters]; exact hx.1.2 i hi
  have hgp : g ≤ (supporters I x).card := Finset.card_le_card hN'p
  obtain ⟨u, hrun, hterm, hch⟩ := hmes
  have hmono : ∀ s t : MESState n P, MESRun I I.cost s t → s.chosen ⊆ t.chosen := by
    intro s t hst
    induction hst with
    | refl s => exact le_rfl
    | step s t u q ρ _ ht _ ih =>
      subst ht; exact (Finset.subset_insert _ _).trans ih
  have hxpre : x ∉ pre := fun hpre => hx.2 (by rw [← hch]; exact hmono _ _ hrun hpre)
  have hlow : ∑ i, low I pre x i < I.cost x := by
    have := equal_split_low_support_payments_lt_rejected_cost I v B_G ∅ pre hgreedy
      (by simp [costSet]; exact hBG) x hxpre
    simpa [low] using this
  have hcx := I.cost_pos x
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsat0 : ∀ i, 0 ≤ costSatisfaction I i Pstar := fun i =>
    Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  by_contra hcon
  push_neg at hcon
  -- key: every member has `c(A_i ∩ P*) + g c(x) ≤ g L`
  have hkey : ∀ i ∈ N', costSatisfaction I i Pstar + (g : ℝ) * I.cost x ≤ (g : ℝ) * L := by
    intro i hi
    have hc := hcon i hi
    have hs := hsat0 i
    rcases le_total g k with hgk | hkg
    · rw [min_eq_left hgk] at hc
      have : (g : ℝ) ≤ k := by exact_mod_cast hgk
      nlinarith
    · rw [min_eq_right hkg] at hc
      have hkg' : (k : ℝ) ≤ g := by exact_mod_cast hkg
      have hxL : I.cost x ≤ L := by
        have : (k : ℝ) * I.cost x ≤ (k : ℝ) * L := by linarith
        exact le_of_mul_le_mul_left this (by linarith)
      nlinarith
  apply mes_ejr_plus_core_individual I pre b hb0 u hrun hterm x (by rw [hch]; exact hx.2)
    N' hne hN'p
  intro i hi
  rw [vs_eq, vs_eq, hch]
  have hpb := pay_bound2 I pre x i g hgpos hgp
  have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
  rw [← hπi] at hpb
  have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
  rw [hsat] at hpb
  have hk' := hkey i hi
  have hLi := hL1 i
  have hli : low I pre x i < I.cost x :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => low_nonneg I pre x j) (Finset.mem_univ i))
      hlow
  have h1 : ((g : ℝ) - 1) * low I pre x i ≤ ((g : ℝ) - 1) * I.cost x :=
    mul_le_mul_of_nonneg_left hli.le (by linarith)
  have h3 : (g : ℝ) * L ≤ (g : ℝ) * π i + (g : ℝ) * b i := by nlinarith
  nlinarith
