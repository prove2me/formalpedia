-- Prove2me | solution 1 for AxiomaticProportionality.proposition_36_sub_core_equivalent
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:42:05.65862+00:00
-- url     : https://prove2.me/submissions/931de70a-976b-4d15-b8a7-c419eb56e542

import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

open AxiomaticProportionality

theorem solution (I : Instance) (W : Finset ℕ) (hW : I.IsCommittee W) :
    W ∈ SubCore I ↔ I.SubCoreDef15Cond W := by
  classical
  constructor
  · intro h T hT l hl hlk N hN hn
    by_contra! hbad
    apply h.2
    let U := I.groupWinners W N
    have hu : U ⊆ W := Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right)
    have hc : T ⊆ I.C := hT.trans Finset.sdiff_subset
    refine ⟨l, hl, hlk, N, U ∪ T, Finset.union_subset (hu.trans hW.1) hc,
      hn, (Finset.card_union_le U T).trans hbad, ?_⟩
    intro i hi
    constructor
    · intro c hc
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1,
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, hc⟩)⟩
    · intro hs
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp (hN hi)).2
      obtain ⟨ha, ht⟩ := Finset.mem_inter.mp hc
      have hx := hs (Finset.mem_inter.mpr ⟨ha, Finset.mem_union_right _ ht⟩)
      exact (Finset.mem_sdiff.mp (hT ht)).2 (Finset.mem_inter.mp hx).2
  · intro h
    refine ⟨hW, ?_⟩
    rintro ⟨l, hl, hlk, N, S, hs, hn, hsl, hm⟩
    have hsub : S \ W ⊆ I.C \ W := Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _)
    have hv : N ⊆ Finset.univ.filter fun i => (I.A i ∩ (S \ W)).Nonempty := by
      intro i hi
      obtain ⟨c, hc, hnot⟩ := Finset.not_subset.mp (hm i hi).2
      obtain ⟨ha, hh⟩ := Finset.mem_inter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, Finset.mem_inter.mpr ⟨ha,
        Finset.mem_sdiff.mpr ⟨hh, fun hw => hnot (Finset.mem_inter.mpr ⟨ha, hw⟩)⟩⟩⟩
    have hg : I.groupWinners W N ⊆ S ∩ W := by
      intro c hc
      obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ((hm i hi).1 hci)).2,
        (Finset.mem_inter.mp hci).2⟩
    have ha := h _ hsub l hl hlk N hv hn
    have hb := Finset.card_le_card hg
    have hc := Finset.card_sdiff_add_card_inter S W
    omega
