-- Prove2me | solution 1 for AxiomaticProportionality.proposition_1_party_list_coincide
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:56:23.754962+00:00
-- url     : https://prove2.me/submissions/da32d241-45f9-4495-bc77-ace7a9c0e3b6

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

open AxiomaticProportionality

theorem P4AP1_nonempty (I : Instance) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (N' : Finset (Fin I.n))
    (hL : I.IsLarge ℓ N') : N'.Nonempty := by
  rcases N'.eq_empty_or_nonempty with h | h
  · subst h
    unfold Instance.IsLarge at hL
    rw [Finset.card_empty, mul_zero] at hL
    have := Nat.mul_le_mul h1 I.n_pos
    omega
  · exact h

def P4AP1_PL (I : Instance) : Prop :=
  ∀ i j : Fin I.n, ∀ c, c ∈ I.A i → c ∈ I.A j → I.A i = I.A j

theorem P4AP1_PL_of (I : Instance) (hI : I.IsPartyList) : P4AP1_PL I := by
  obtain ⟨P, -, hdisj, -, hAP⟩ := hI
  intro i j c hi hj
  by_contra hne
  exact Finset.disjoint_left.1 (hdisj (hAP i) (hAP j) hne) hi hj

theorem P4AP1_ejrp_ejr (I : Instance) (W : Finset ℕ) (h : W ∈ EJRPlus I) : W ∈ EJR I := by
  obtain ⟨hcom, h⟩ := h
  refine ⟨hcom, ?_⟩
  intro ℓ h1 h2 N' hL hcoh
  by_cases hc : ∃ c ∈ I.commonApprovals N', c ∉ W
  · obtain ⟨c, hc, hcW⟩ := hc
    have hcC := (Finset.mem_filter.1 hc).1
    have hcA := (Finset.mem_filter.1 hc).2
    exact h ℓ h1 h2 c (Finset.mem_sdiff.2 ⟨hcC, hcW⟩) N'
      (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hcA j hj⟩) hL
  · push Not at hc
    obtain ⟨i, hi⟩ := P4AP1_nonempty I ℓ h1 N' hL
    refine ⟨i, hi, le_trans hcoh (Finset.card_le_card ?_)⟩
    intro x hx
    exact Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hx).2 i hi, hc x hx⟩

theorem P4AP1_ejrp_pjrp (I : Instance) (W : Finset ℕ) (h : W ∈ EJRPlus I) : W ∈ PJRPlus I := by
  obtain ⟨hcom, h⟩ := h
  refine ⟨hcom, ?_⟩
  intro ℓ h1 h2 c hc N' hN hL
  obtain ⟨i, hi, hle⟩ := h ℓ h1 h2 c hc N' hN hL
  exact le_trans hle (Finset.card_le_card (fun x hx => Finset.mem_biUnion.2 ⟨i, hi, hx⟩))

theorem P4AP1_ejr_pjr (I : Instance) (W : Finset ℕ) (h : W ∈ EJR I) : W ∈ PJR I := by
  obtain ⟨hcom, h⟩ := h
  refine ⟨hcom, ?_⟩
  intro ℓ h1 h2 N' hL hcoh
  obtain ⟨i, hi, hle⟩ := h ℓ h1 h2 N' hL hcoh
  exact le_trans hle (Finset.card_le_card (fun x hx => Finset.mem_biUnion.2 ⟨i, hi, hx⟩))

theorem P4AP1_pjrp_pjr (I : Instance) (W : Finset ℕ) (h : W ∈ PJRPlus I) : W ∈ PJR I := by
  obtain ⟨hcom, h⟩ := h
  refine ⟨hcom, ?_⟩
  intro ℓ h1 h2 N' hL hcoh
  by_cases hc : ∃ c ∈ I.commonApprovals N', c ∉ W
  · obtain ⟨c, hc, hcW⟩ := hc
    have hcC := (Finset.mem_filter.1 hc).1
    have hcA := (Finset.mem_filter.1 hc).2
    exact h ℓ h1 h2 c (Finset.mem_sdiff.2 ⟨hcC, hcW⟩) N'
      (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hcA j hj⟩) hL
  · push Not at hc
    obtain ⟨i, hi⟩ := P4AP1_nonempty I ℓ h1 N' hL
    refine le_trans hcoh (Finset.card_le_card ?_)
    intro x hx
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hx).2 i hi, hc x hx⟩⟩

theorem P4AP1_pjr_lq (I : Instance) (W : Finset ℕ) (h : W ∈ PJR I) : W ∈ I.LQ := by
  obtain ⟨hcom, h⟩ := h
  refine ⟨hcom, ?_⟩
  intro i
  by_contra hcon
  push Not at hcon
  set N' := I.partyVoters i with hN'
  have hAN : ∀ j ∈ N', I.A j = I.A i := fun j hj => (Finset.mem_filter.1 hj).2
  have hlt1 := lt_of_lt_of_le hcon (min_le_left _ _)
  have hlt2 := lt_of_lt_of_le hcon (min_le_right _ _)
  have hlarge : ((W ∩ I.A i).card + 1) * I.n ≤ I.k * N'.card :=
    (Nat.le_div_iff_mul_le I.n_pos).1 hlt1
  have hNn : N'.card ≤ I.n := by
    calc N'.card ≤ (Finset.univ : Finset (Fin I.n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = I.n := by simp
  have hk : (W ∩ I.A i).card + 1 ≤ I.k := by
    by_contra hk
    push Not at hk
    have : I.k * N'.card ≤ I.k * I.n := Nat.mul_le_mul_left _ hNn
    have : I.k * I.n < ((W ∩ I.A i).card + 1) * I.n := Nat.mul_lt_mul_of_pos_right hk I.n_pos
    omega
  have hcoh : I.IsCohesive ((W ∩ I.A i).card + 1) N' := by
    unfold Instance.IsCohesive
    have hsub : I.A i ⊆ I.commonApprovals N' := by
      intro c hc
      refine Finset.mem_filter.2 ⟨I.A_subset i hc, fun j hj => ?_⟩
      rw [hAN j hj]
      exact hc
    exact le_trans hlt2 (Finset.card_le_card hsub)
  have := h _ (by omega) hk N' hlarge hcoh
  have hgw : I.groupWinners W N' ⊆ W ∩ I.A i := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
    rw [hAN j hj] at hx
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hx).1⟩
  have := Finset.card_le_card hgw
  omega

theorem P4AP1_lq_ejrp (I : Instance) (hPL : P4AP1_PL I) (W : Finset ℕ) (hW : W ∈ I.LQ) :
    W ∈ EJRPlus I := by
  obtain ⟨hcom, hlq⟩ := hW
  refine ⟨hcom, ?_⟩
  intro ℓ h1 h2 c hc N' hN hL
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := P4AP1_nonempty I ℓ h1 N' hL
  have hcA : ∀ j ∈ N', c ∈ I.A j := fun j hj => (Finset.mem_filter.1 (hN hj)).2
  have hsame : ∀ j ∈ N', I.A j = I.A i := fun j hj => hPL j i c (hcA j hj) (hcA i hi)
  have hNsub : N' ⊆ I.partyVoters i :=
    fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsame j hj⟩
  have hℓq : ℓ ≤ I.k * (I.partyVoters i).card / I.n := by
    rw [Nat.le_div_iff_mul_le I.n_pos]
    exact le_trans hL (Nat.mul_le_mul_left _ (Finset.card_le_card hNsub))
  have hlt : (W ∩ I.A i).card < (I.A i).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun h => ?_⟩
    have : c ∈ W ∩ I.A i := by rw [h]; exact hcA i hi
    exact (Finset.mem_sdiff.1 hc).2 (Finset.mem_inter.1 this).1
  have h3 := hlq i
  have h4 := hcon i hi
  rw [Finset.inter_comm] at h4
  generalize I.k * (I.partyVoters i).card / I.n = q at *
  omega

theorem P4AP1_core_lq (I : Instance) (W : Finset ℕ) (h : W ∈ Core I) : W ∈ I.LQ := by
  obtain ⟨hcom, h⟩ := h
  refine ⟨hcom, ?_⟩
  intro i
  by_contra hcon
  push Not at hcon
  have hlt1 := lt_of_lt_of_le hcon (min_le_left _ _)
  have hlt2 := lt_of_lt_of_le hcon (min_le_right _ _)
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := I.A i) (n := (W ∩ I.A i).card + 1)
    (by omega)
  apply h
  refine ⟨I.partyVoters i, T, ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩,
    hT.trans (I.A_subset i), ?_, ?_⟩
  · rw [hTc]
    exact (Nat.le_div_iff_mul_le I.n_pos).1 hlt1
  · intro j hj
    have hj' : I.A j = I.A i := (Finset.mem_filter.1 hj).2
    rw [hj', Finset.inter_eq_right.2 hT, hTc, Finset.inter_comm]
    omega

theorem P4AP1_lq_core (I : Instance) (hPL : P4AP1_PL I) (W : Finset ℕ) (hW : W ∈ I.LQ) :
    W ∈ Core I := by
  obtain ⟨hcom, hlq⟩ := hW
  refine ⟨hcom, ?_⟩
  rintro ⟨N', T, hne, hTC, hTL, hlt⟩
  -- per-voter strict bound
  have hvoter : ∀ i ∈ N', I.k * (I.partyVoters i).card < (I.A i ∩ T).card * I.n := by
    intro i hi
    have h3 := hlq i
    have h4 := hlt i hi
    have h5 : (I.A i ∩ T).card ≤ (I.A i).card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.inter_comm W] at h3
    have hq : I.k * (I.partyVoters i).card / I.n + 1 ≤ (I.A i ∩ T).card := by
      generalize I.k * (I.partyVoters i).card / I.n = q at *
      omega
    have := Nat.lt_mul_div_succ (I.k * (I.partyVoters i).card) I.n_pos
    calc I.k * (I.partyVoters i).card < I.n * (I.k * (I.partyVoters i).card / I.n + 1) := this
      _ ≤ I.n * (I.A i ∩ T).card := Nat.mul_le_mul_left _ hq
      _ = (I.A i ∩ T).card * I.n := Nat.mul_comm _ _
  set Q := N'.image I.A with hQ
  have hcardN : N'.card = ∑ P ∈ Q, (N'.filter (fun x => I.A x = P)).card :=
    Finset.card_eq_sum_card_image I.A N'
  have hparty : ∀ P ∈ Q, I.k * (N'.filter (fun x => I.A x = P)).card < (P ∩ T).card * I.n := by
    intro P hP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
    have hsub : N'.filter (fun x => I.A x = I.A i) ⊆ I.partyVoters i := by
      intro x hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) (hvoter i hi)
  have hQne : Q.Nonempty := hne.image _
  have hsum : I.k * N'.card < (∑ P ∈ Q, (P ∩ T).card) * I.n := by
    rw [hcardN, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty hQne hparty
  have hdisj : (Q : Set (Finset ℕ)).PairwiseDisjoint (fun P => P ∩ T) := by
    intro P hP P' hP' hne'
    have hP2 : P ∈ N'.image I.A := hP
    have hP2' : P' ∈ N'.image I.A := hP'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hP2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hP2'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hne' (hPL i j x (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx').1)
  have hTsum : ∑ P ∈ Q, (P ∩ T).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨P, _, hx⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_inter.1 hx).2
  have : (∑ P ∈ Q, (P ∩ T).card) * I.n ≤ T.card * I.n := Nat.mul_le_mul_right _ hTsum
  omega

theorem solution (I : Instance) (hI : I.IsPartyList) :
    I.LQ = PJR I ∧ PJR I = PJRPlus I ∧ PJRPlus I = EJR I ∧ EJR I = EJRPlus I ∧
      EJRPlus I = Core I := by
  have hPL := P4AP1_PL_of I hI
  have eEJRP : EJRPlus I = I.LQ := Set.ext fun W =>
    ⟨fun h => P4AP1_pjr_lq I W (P4AP1_ejr_pjr I W (P4AP1_ejrp_ejr I W h)),
     fun h => P4AP1_lq_ejrp I hPL W h⟩
  have eEJR : EJR I = I.LQ := Set.ext fun W =>
    ⟨fun h => P4AP1_pjr_lq I W (P4AP1_ejr_pjr I W h),
     fun h => P4AP1_ejrp_ejr I W (P4AP1_lq_ejrp I hPL W h)⟩
  have ePJRP : PJRPlus I = I.LQ := Set.ext fun W =>
    ⟨fun h => P4AP1_pjr_lq I W (P4AP1_pjrp_pjr I W h),
     fun h => P4AP1_ejrp_pjrp I W (P4AP1_lq_ejrp I hPL W h)⟩
  have ePJR : PJR I = I.LQ := Set.ext fun W =>
    ⟨fun h => P4AP1_pjr_lq I W h,
     fun h => P4AP1_ejr_pjr I W (P4AP1_ejrp_ejr I W (P4AP1_lq_ejrp I hPL W h))⟩
  have eCore : Core I = I.LQ := Set.ext fun W =>
    ⟨fun h => P4AP1_core_lq I W h, fun h => P4AP1_lq_core I hPL W h⟩
  rw [eEJRP, eEJR, ePJRP, ePJR, eCore]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
