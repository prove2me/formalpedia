-- Prove2me | solution 1 for MixedEFM.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:36.078849+00:00
-- url     : https://prove2.me/submissions/42115ad7-097e-41a9-9298-f1189a11179f

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

open MixedEFM
noncomputable section

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (A : Allocation Agent Item) (i j : Agent) (S : Finset Item)
    (hS : S ⊆ A.bundle j) (hmin : Bundles.GoodMinimal I S)
    (h : I.utility i (A.bundle i) ≥ I.utility i (A.bundle j \ S)) :
    Fairness.EF1Toward I A i j := by
  by_cases hij : i = j
  · exact Or.inl (by rw [hij])
  have decomp : I.utility i (A.bundle j) = I.utility i (A.bundle j \ S) + I.utility i S :=
    (Finset.sum_sdiff hS).symm
  by_cases hp : I.utility i S ≤ 0
  · left; linarith
  have hex : ∃ g ∈ S, 0 ≤ I.value i g := by
    by_contra! hn
    exact hp (Finset.sum_nonpos fun g hg => (hn g hg).le)
  obtain ⟨g,hg,hv⟩ := hex
  have hj := hS hg
  have hi : g ∉ A.bundle i := fun hgi => hij
    (((Finset.mem_filter.mp hgi).2).symm.trans (Finset.mem_filter.mp hj).2)
  refine Or.inr ⟨g, Finset.mem_union_right _ hj, ?_⟩
  rw [Finset.erase_eq_of_notMem hi]
  have eS : I.utility i (S.erase g) + I.value i g = I.utility i S :=
    Finset.sum_erase_add _ _ hg
  have eJ : I.utility i ((A.bundle j).erase g) + I.value i g = I.utility i (A.bundle j) :=
    Finset.sum_erase_add _ _ hj
  linarith [hmin.2 i g hg hv]
