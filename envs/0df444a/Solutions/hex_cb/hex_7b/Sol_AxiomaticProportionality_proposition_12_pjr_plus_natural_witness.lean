-- Prove2me | solution 1 for AxiomaticProportionality.proposition_12_pjr_plus_natural_witness
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:35:15.837239+00:00
-- url     : https://prove2.me/submissions/fd136dbc-d3bc-4c06-8b91-e056f75ec73b

import Mathlib
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

open AxiomaticProportionality

theorem P4AP12_nonempty (I : Instance) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (N' : Finset (Fin I.n))
    (hL : I.IsLarge ℓ N') : N'.Nonempty := by
  rcases N'.eq_empty_or_nonempty with h | h
  · subst h
    unfold Instance.IsLarge at hL
    rw [Finset.card_empty, mul_zero] at hL
    have := Nat.mul_le_mul h1 I.n_pos
    omega
  · exact h

theorem P4AP12_wf : IsWitnessFunction PJRPlus wPJRPlus := by
  refine ⟨?_, ?_, ?_⟩
  · intro I W _ h
    obtain ⟨ℓ, h1, -, c, -, -, hL, -⟩ := h
    have := P4AP12_nonempty I ℓ h1 ∅ hL
    simp at this
  · intro I W hW
    constructor
    · intro hW'
      change W ∈ {W | I.IsCommittee W ∧ I.PJRPlusCond W} at hW'
      ext N'
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ℓ, h1, h2, c, hc, hN, hL, hlt⟩
      exact absurd (hlt) (not_lt.2 (hW'.2 ℓ h1 h2 c hc N' hN hL))
    · intro he
      change W ∈ {W | I.IsCommittee W ∧ I.PJRPlusCond W}
      refine ⟨hW, ?_⟩
      intro ℓ h1 h2 c hc N' hN hL
      by_contra hcon
      push_neg at hcon
      have : N' ∈ wPJRPlus I W := ⟨ℓ, h1, h2, c, hc, hN, hL, hcon⟩
      rw [he] at this
      exact this
  · intro I I₂ W W₂ N' N₂ hn hN' hemb
    obtain ⟨ℓ, h1, h2, c, hc, hNc, hL, hlt⟩ := hN'
    obtain ⟨hk, hW, hW₂, φN, φC, hbij, hinj, hmaps, himg, hiff⟩ := hemb
    obtain ⟨j0, hj0⟩ := P4AP12_nonempty I ℓ h1 N' hL
    have hcA : ∀ j ∈ N', c ∈ I.A j := by
      intro j hj
      have := hNc hj
      simpa [Instance.supporters] using this
    have hcrel : c ∈ I.relevant W N' := by
      unfold Instance.relevant
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j0, hj0, hcA j0 hj0⟩)
    have hWrel : ∀ w ∈ W, w ∈ I.relevant W N' := fun w hw => Finset.mem_union_left _ hw
    have hc2 : ∀ j ∈ N', φC c ∈ I₂.A (φN j) := fun j hj => (hiff j hj c hcrel).1 (hcA j hj)
    have hcard : N'.card = N₂.card :=
      Finset.card_nbij φN (fun a ha => hbij.mapsTo ha) hbij.injOn hbij.surjOn
    refine ⟨ℓ, h1, hk ▸ h2, φC c, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨I₂.A_subset _ (hc2 j0 hj0), ?_⟩
      rw [← himg]
      intro hm
      obtain ⟨w, hw, hwc⟩ := Finset.mem_image.1 hm
      have := hinj (hWrel w hw) hcrel hwc
      subst this
      exact (Finset.mem_sdiff.1 hc).2 hw
    · intro j₂ hj₂
      obtain ⟨j, hj, rfl⟩ := hbij.surjOn hj₂
      simpa [Instance.supporters] using hc2 j hj
    · unfold Instance.IsLarge at hL ⊢
      have e : ℓ * I₂.n = ℓ * I.n := congrArg (ℓ * ·) hn
      rw [e, hk, ← hcard]
      exact hL
    · have hsub : I₂.groupWinners W₂ N₂ ⊆ (I.groupWinners W N').image φC := by
        intro x hx
        obtain ⟨j₂, hj₂, hx⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨j, hj, rfl⟩ := hbij.surjOn hj₂
        rw [Finset.mem_inter] at hx
        rw [← himg] at hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx.2
        exact Finset.mem_image.2 ⟨w, Finset.mem_biUnion.2 ⟨j, hj,
          Finset.mem_inter.2 ⟨(hiff j hj w (hWrel w hw)).2 hx.1, hw⟩⟩, rfl⟩
      exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le) hlt

theorem solution :
    CohesivenessBased PJRPlus wPJRPlus ∧ MergeProofness PJRPlus wPJRPlus := by
  refine ⟨⟨P4AP12_wf, ?_⟩, ⟨P4AP12_wf, ?_⟩⟩
  · intro I W _ _ N' hN'
    obtain ⟨ℓ, h1, h2, c, hc, hNc, hL, hlt⟩ := hN'
    refine ⟨c, fun i hi => ?_⟩
    have := hNc hi
    simp only [Instance.supporters, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Finset.mem_sdiff.2 ⟨this, (Finset.mem_sdiff.1 hc).2⟩
  · intro I W _ N' hN' A' hA' hout hin
    obtain ⟨ℓ, h1, h2, c, hc, hNc, hL, hlt⟩ := hN'
    refine ⟨ℓ, h1, h2, c, hc, ?_, hL, ?_⟩
    · intro i hi
      have := (Finset.mem_filter.1 (hNc hi)).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact (hin i hi).1 this
    · have hsub : (I.withProfile A' hA').groupWinners W N' ⊆ I.groupWinners W N' := by
        intro x hx
        obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
        have hx' : x ∈ A' i ∧ x ∈ W := Finset.mem_inter.1 hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 ((hin i hi).2 hx'.1)
        exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_inter.2 ⟨hxj, hx'.2⟩⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt
