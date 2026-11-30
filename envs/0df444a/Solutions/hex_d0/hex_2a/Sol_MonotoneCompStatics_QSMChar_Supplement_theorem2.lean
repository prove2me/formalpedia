-- Prove2me | solution 1 for MonotoneCompStatics.QSMChar.Supplement.theorem2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:08.083247+00:00
-- url     : https://prove2.me/submissions/bdc43d8a-689d-410b-ae2a-d417489dbeb1

import Mathlib
import Definitions.hex_8c.hex_b1.Def_Supermodularity_Lattices_Subcomplete
import Definitions.hex_5e.hex_01.Def_Supermodularity_Lattices_InducedSetOrder


theorem solution {X : Type*} [Lattice X] (S S' : Set X)
    (hne : S.Nonempty) (hne' : S'.Nonempty) :
    ((Supermodularity.Lattices.Subcomplete S ∧ Supermodularity.Lattices.Subcomplete S' ∧
        Supermodularity.Lattices.InducedSetOrder S' S) ↔
      ∃ (R : Set X) (a b : X), Supermodularity.Lattices.Subcomplete R ∧
        IsGLB S a ∧ IsLUB S' b ∧ S = R ∩ Set.Ici a ∧ S' = R ∩ Set.Iic b) ∧
    ((Supermodularity.Lattices.Subcomplete S ∧ Supermodularity.Lattices.Subcomplete S' ∧
        Supermodularity.Lattices.InducedSetOrder S' S) →
      Supermodularity.Lattices.Subcomplete (S ∪ S')) := by
        have key : (Supermodularity.Lattices.Subcomplete S ∧ Supermodularity.Lattices.Subcomplete S' ∧
              Supermodularity.Lattices.InducedSetOrder S' S) →
            Supermodularity.Lattices.Subcomplete (S ∪ S') := by
          rintro ⟨⟨hSl, hS⟩, ⟨hSl', hS'⟩, hord⟩
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rintro x (hx | hx) y (hy | hy)
            · exact Or.inl (hSl.supClosed hx hy)
            · rw [sup_comm]; exact Or.inl (hord hy hx).2
            · exact Or.inl (hord hx hy).2
            · exact Or.inr (hSl'.supClosed hx hy)
          · rintro x (hx | hx) y (hy | hy)
            · exact Or.inl (hSl.infClosed hx hy)
            · rw [inf_comm]; exact Or.inr (hord hy hx).1
            · exact Or.inr (hord hx hy).1
            · exact Or.inr (hSl'.infClosed hx hy)
          · intro U hU hUne
            have hUeq : U = (U ∩ S) ∪ (U ∩ S') := by
              rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hU]
            by_cases h1 : (U ∩ S).Nonempty
            · by_cases h2 : (U ∩ S').Nonempty
              · obtain ⟨⟨s1, hs1, hs1S⟩, ⟨i1, hi1, hi1S⟩⟩ := hS Set.inter_subset_right h1
                obtain ⟨⟨s2, hs2, hs2S⟩, ⟨i2, hi2, hi2S⟩⟩ := hS' Set.inter_subset_right h2
                refine ⟨⟨s1 ⊔ s2, ?_, ?_⟩, ⟨i1 ⊓ i2, ?_, ?_⟩⟩
                · rw [hUeq]; exact hs1.union hs2
                · rw [sup_comm]; exact Or.inl (hord hs2S hs1S).2
                · rw [hUeq]; exact hi1.union hi2
                · rw [inf_comm]; exact Or.inr (hord hi2S hi1S).1
              · have hsub : U ⊆ S := by
                  intro x hx
                  rcases hU hx with h | h
                  · exact h
                  · exact absurd ⟨x, hx, h⟩ h2
                obtain ⟨⟨s1, hs1, hs1S⟩, ⟨i1, hi1, hi1S⟩⟩ := hS hsub hUne
                exact ⟨⟨s1, hs1, Or.inl hs1S⟩, ⟨i1, hi1, Or.inl hi1S⟩⟩
            · have hsub : U ⊆ S' := by
                intro x hx
                rcases hU hx with h | h
                · exact absurd ⟨x, hx, h⟩ h1
                · exact h
              obtain ⟨⟨s1, hs1, hs1S⟩, ⟨i1, hi1, hi1S⟩⟩ := hS' hsub hUne
              exact ⟨⟨s1, hs1, Or.inr hs1S⟩, ⟨i1, hi1, Or.inr hi1S⟩⟩
        refine ⟨⟨fun h => ?_, ?_⟩, key⟩
        · obtain ⟨⟨hSl, hS⟩, ⟨hSl', hS'⟩, hord⟩ := h
          obtain ⟨-, ⟨a, ha, haS⟩⟩ := hS (subset_refl S) hne
          obtain ⟨⟨b, hb, hbS⟩, -⟩ := hS' (subset_refl S') hne'
          refine ⟨S ∪ S', a, b, key ⟨⟨hSl, hS⟩, ⟨hSl', hS'⟩, hord⟩, ha, hb, ?_, ?_⟩
          · ext x
            constructor
            · intro hx; exact ⟨Or.inl hx, ha.1 hx⟩
            · rintro ⟨hx | hx, hxa⟩
              · exact hx
              · have := (hord hx haS).2
                rwa [sup_eq_left.mpr hxa] at this
          · ext x
            constructor
            · intro hx; exact ⟨Or.inr hx, hb.1 hx⟩
            · rintro ⟨hx | hx, hxb⟩
              · have := (hord hbS hx).1
                rwa [inf_eq_right.mpr hxb] at this
              · exact hx
        · rintro ⟨R, a, b, ⟨hRl, hR⟩, ha, hb, hSeq, hS'eq⟩
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [hSeq]
            rintro x ⟨hxR, hxa⟩ y ⟨hyR, hya⟩
            exact ⟨hRl.supClosed hxR hyR, le_sup_of_le_left hxa⟩
          · rw [hSeq]
            rintro x ⟨hxR, hxa⟩ y ⟨hyR, hya⟩
            exact ⟨hRl.infClosed hxR hyR, le_inf hxa hya⟩
          · intro U hU hUne
            have hUR : U ⊆ R := fun x hx => by rw [hSeq] at hU; exact (hU hx).1
            obtain ⟨⟨s, hs, hsR⟩, ⟨i, hi, hiR⟩⟩ := hR hUR hUne
            obtain ⟨u, hu⟩ := hUne
            refine ⟨⟨s, hs, ?_⟩, ⟨i, hi, ?_⟩⟩
            · rw [hSeq]
              exact ⟨hsR, le_trans (ha.1 (hU hu)) (hs.1 hu)⟩
            · rw [hSeq]
              exact ⟨hiR, hi.2 (fun x hx => ha.1 (hU hx))⟩
          · rw [hS'eq]
            rintro x ⟨hxR, hxa⟩ y ⟨hyR, hya⟩
            exact ⟨hRl.supClosed hxR hyR, sup_le hxa hya⟩
          · rw [hS'eq]
            rintro x ⟨hxR, hxa⟩ y ⟨hyR, hya⟩
            exact ⟨hRl.infClosed hxR hyR, inf_le_of_left_le hxa⟩
          · intro U hU hUne
            have hUR : U ⊆ R := fun x hx => by rw [hS'eq] at hU; exact (hU hx).1
            obtain ⟨⟨s, hs, hsR⟩, ⟨i, hi, hiR⟩⟩ := hR hUR hUne
            obtain ⟨u, hu⟩ := hUne
            refine ⟨⟨s, hs, ?_⟩, ⟨i, hi, ?_⟩⟩
            · rw [hS'eq]
              exact ⟨hsR, hs.2 (fun x hx => hb.1 (hU hx))⟩
            · rw [hS'eq]
              exact ⟨hiR, le_trans (hi.1 hu) (hb.1 (hU hu))⟩
          · intro x hx y hy
            have hx' := hx
            have hy' := hy
            rw [hS'eq] at hx'
            rw [hSeq] at hy'
            constructor
            · rw [hS'eq]
              exact ⟨hRl.infClosed hx'.1 hy'.1, inf_le_of_left_le hx'.2⟩
            · rw [hSeq]
              exact ⟨hRl.supClosed hx'.1 hy'.1, le_sup_of_le_right hy'.2⟩
