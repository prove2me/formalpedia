-- Prove2me | solution 1 for AxiomaticProportionality.proposition_19_npr_profile
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:02:59.446248+00:00
-- url     : https://prove2.me/submissions/ebae154e-93d7-46ef-b8ea-a9f4de81cbd0

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

import Theorems.hex_78.hex_ed.Thm_AxiomaticProportionality_proposition_17_npr_witness

open AxiomaticProportionality

private theorem large_nonempty (I : Instance) (l : ℕ) (hl : 1 ≤ l) {S : Finset (Fin I.n)}
    (hh : I.IsLarge l S) : S.Nonempty := by
  by_contra hn
  have hp := Nat.mul_pos hl I.n_pos
  unfold Instance.IsLarge at hh
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero] at hh
  omega

private theorem in_support (I : Instance) (c : ℕ) (i : Fin I.n) :
    i ∈ I.supporters c ↔ c ∈ I.A i :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private theorem party_group (I : Instance) (hp : I.IsPartyList) (i : Fin I.n) {c : ℕ}
    (hc : c ∈ I.A i) : I.supporters c = I.partyVoters i := by
  obtain ⟨P, _, hd, _, ha⟩ := hp
  ext j
  simp only [Instance.supporters, Instance.partyVoters, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    by_contra hn
    have hdis : Disjoint (I.A j) (I.A i) := hd (ha j) (ha i) hn
    exact Finset.disjoint_left.mp hdis hj hc
  · intro h
    rwa [h]

private theorem party_floor (I : Instance) (hp : I.IsPartyList)
    (W : Finset ℕ) (hw : W ∈ I.LQ) (l : ℕ) (c : ℕ) (hc : c ∈ I.C \ W)
    (N : Finset (Fin I.n)) (hs : N ⊆ I.supporters c) (hn : I.IsLarge l N) :
    ∀ i ∈ N, l ≤ (I.A i ∩ W).card := by
  intro i hi
  have ha := (in_support I c i).mp (hs hi)
  have hlt : (I.A i ∩ W).card < (I.A i).card := by
    apply Finset.card_lt_card
    exact ⟨Finset.inter_subset_left, fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mp (h ha)).2⟩
  have hf := hw.2 i
  rw [Finset.inter_comm] at hf
  rw [party_group I hp i ha] at hs
  have hq : l ≤ I.k * (I.partyVoters i).card / I.n :=
    (Nat.le_div_iff_mul_le I.n_pos).mpr (le_trans hn (Nat.mul_le_mul_left _ (Finset.card_le_card hs)))
  exact hq.trans ((min_le_iff.mp hf).resolve_right hlt.not_ge)

private theorem integer_test (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W) :
    W ∈ NPR I ↔ ∀ l, 1 ≤ l → l ≤ I.k → ∀ c ∈ I.C \ W, ∀ N ⊆ I.supporters c,
      I.IsLarge l N → l * N.card < (∑ i ∈ N, (I.A i ∩ W).card) + N.card := by
  rw [proposition_17_npr_witness.1.1.2.1 I W hw]
  constructor
  · intro he l hl hk c hc N hs hn
    by_contra! hb
    have h : N ∈ wNPR I W := ⟨l,hl,hk,c,hc,hs,hn,hb⟩
    rw [he] at h
    exact False.elim h
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro N ⟨l,hl,hk,c,hc,hs,hn,hb⟩
    exact (h l hl hk c hc N hs hn).not_ge hb

private theorem nmono : Monotonicity NPR := by
  intro I W hw A' hA hm
  let J := I.withProfile A' hA
  apply (integer_test J W hw.1).mpr
  intro l hl hk c hc N hs hn
  have hsub : N ⊆ I.supporters c := by
    intro i hi
    have ha : c ∈ A' i := (Finset.mem_filter.mp (hs hi)).2
    apply (in_support I c i).mpr
    by_contra he
    exact (Finset.mem_sdiff.mp hc).2 ((hm i).2 (Finset.mem_sdiff.mpr ⟨ha,he⟩))
  have hh := (integer_test I W hw.1).mp hw l hl hk c hc N hsub hn
  apply lt_of_lt_of_le hh
  exact Nat.add_le_add_right (Finset.sum_le_sum
    (fun i _ => Finset.card_le_card (Finset.inter_subset_inter_right (hm i).1))) _

private theorem nswap : IndependenceOfApprovalSwaps NPR := by
  intro I W hw A' hA hm
  let J := I.withProfile A' hA
  apply (integer_test J W hw.1).mpr
  intro l hl hk c hc N hs hn
  have hsub : N ⊆ I.supporters c := by
    intro i hi
    have ha : c ∈ A' i := (Finset.mem_filter.mp (hs hi)).2
    have ht : c ∈ I.A i \ W :=
      (hm i).1 ▸ (Finset.mem_sdiff.mpr ⟨ha,(Finset.mem_sdiff.mp hc).2⟩ : c ∈ A' i \ W)
    exact (in_support I c i).mpr (Finset.mem_sdiff.mp ht).1
  have hh := (integer_test I W hw.1).mp hw l hl hk c hc N hsub hn
  have heq : ∑ i ∈ N, (J.A i ∩ W).card = ∑ i ∈ N, (I.A i ∩ W).card :=
    Finset.sum_congr rfl (fun i _ => (hm i).2)
  rw [heq]
  exact hh

private theorem nref : Refines NPR EJRPlus := by
  intro I W hw
  refine ⟨hw.1,?_⟩
  intro l hl hk c hc N hs hn
  have hh := (integer_test I W hw.1).mp hw l hl hk c hc N hs hn
  by_contra! hb
  apply hh.not_ge
  calc
    _ = ∑ i ∈ N, ((I.A i ∩ W).card + 1) := by simp [Finset.sum_add_distrib]
    _ ≤ ∑ _ ∈ N, l := Finset.sum_le_sum (fun i hi => hb i hi)
    _ = l * N.card := by simp [Nat.mul_comm]

private theorem party_obstruction (I : Instance) (hp : I.IsPartyList)
    (W : Finset ℕ) (hw : I.IsCommittee W) (hn : W ∉ I.LQ) :
    ∃ (i : Fin I.n) (c : ℕ), c ∈ I.C \ W ∧ ∃ l, 1 ≤ l ∧ l ≤ I.k ∧
      I.IsLarge l (I.supporters c) ∧ (I.A i ∩ W).card < l ∧
      ∀ j ∈ I.supporters c, I.A j = I.A i := by
  classical
  have h : ¬ ∀ i : Fin I.n, min (I.k * (I.partyVoters i).card / I.n) (I.A i).card ≤
      (W ∩ I.A i).card := fun hx => hn ⟨hw,hx⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.inter_comm] at hi
  obtain ⟨hm, hc⟩ := lt_min_iff.mp hi
  obtain ⟨c, ha, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hs := party_group I hp i ha
  have hu : (I.A i ∩ W).card < I.k := by
    by_contra! he
    have hcard : (I.partyVoters i).card ≤ I.n := by simpa using Finset.card_le_univ (I.partyVoters i)
    have hx := (Nat.le_div_iff_mul_le I.n_pos).mp (show (I.A i ∩ W).card + 1 ≤
      I.k * (I.partyVoters i).card / I.n from hm)
    have hy := Nat.mul_le_mul_left I.k hcard
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le he) I.n_pos).not_ge (hx.trans hy)
  refine ⟨i, c, Finset.mem_sdiff.mpr ⟨I.A_subset i ha, fun h => hn (Finset.mem_inter.mpr ⟨ha,h⟩)⟩,
    (I.A i ∩ W).card + 1, by omega, hu, ?_, by omega, ?_⟩
  · rw [hs]
    exact (Nat.le_div_iff_mul_le I.n_pos).mp hm
  · rw [hs]
    exact fun j hj => (Finset.mem_filter.mp hj).2

private theorem pquota : LowerQuota NPR := by
  intro I hp W hw
  have hh := nref I hw
  by_contra hn
  obtain ⟨i,c,hc,l,hl,hk,hg,hb,he⟩ := party_obstruction I hp W hh.1 hn
  obtain ⟨j,hj,hv⟩ := hh.2 l hl hk c hc _ (Finset.Subset.refl _) hg
  rw [he j hj] at hv
  exact hb.not_ge hv

theorem solution :
    IsWitnessFunction NPR wNPR ∧ CohesivenessBased NPR wNPR ∧ LowerQuotaExtension NPR ∧
      Monotonicity NPR ∧ IndependenceOfApprovalSwaps NPR ∧
      ¬∃ w : WitnessFn, IndividualDiscontentment NPR w := by
  classical
  have h := proposition_17_npr_witness
  refine ⟨h.1.1,h.1,?_,nmono,nswap,h.2⟩
  intro I hp
  apply Set.Subset.antisymm (pquota I hp)
  intro W hw
  apply (integer_test I W hw.1).mpr
  intro l hl hk c hc N hs hn
  have hpos := Finset.card_pos.mpr (large_nonempty I l hl hn)
  have hf := party_floor I hp W hw l c hc N hs hn
  have hle : l * N.card ≤ ∑ i ∈ N, (I.A i ∩ W).card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum hf : (∑ _ ∈ N, l) ≤ ∑ i ∈ N, (I.A i ∩ W).card)
  exact lt_of_le_of_lt hle (Nat.lt_add_of_pos_right hpos)
