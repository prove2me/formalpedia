-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.restrict_IH
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:43.385503+00:00
-- url     : https://prove2.me/submissions/74963429-08cf-42a1-b3dc-d97ae62b1feb

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.ENGAAux

theorem enga_mem_restrictCNF' {α : Type} [DecidableEq α] {V : Finset α} (F : CNF α)
    (ρ : Restriction V) (d : Clause α) :
    d ∈ restrictCNF F ρ ↔ (∃ c ∈ F, (Disjoint c.1 ρ.pos ∧ Disjoint c.2 ρ.neg) ∧
      (c.1 \ ρ.support, c.2 \ ρ.support) = d) ∨ d ∈ ρ.extra := by
  unfold restrictCNF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem enga_restrict_props {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F)
    (ρ : Restriction V) (hem : Monotone ρ.extra) (hew : Width 3 ρ.extra) :
    ValidCNF (V \ ρ.support) (restrictCNF F ρ) ∧ Monotone (restrictCNF F ρ) ∧
      Width 3 (restrictCNF F ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rcases (enga_mem_restrictCNF' F ρ d).mp hd with ⟨c, hc, _, rfl⟩ | hd
    · obtain ⟨h1, h2, h3⟩ := hv c hc
      refine ⟨Finset.sdiff_subset_sdiff h1 le_rfl, Finset.sdiff_subset_sdiff h2 le_rfl, ?_⟩
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset h3)
    · exact ρ.extra_valid d hd
  · intro d hd
    rcases (enga_mem_restrictCNF' F ρ d).mp hd with ⟨c, hc, _, rfl⟩ | hd
    · simp [hm c hc]
    · exact hem d hd
  · intro d hd
    rcases (enga_mem_restrictCNF' F ρ d).mp hd with ⟨c, hc, _, rfl⟩ | hd
    · have := hw c hc
      unfold Clause.width at this ⊢
      have a1 := Finset.card_le_card (Finset.sdiff_subset (s := c.1) (t := ρ.support))
      have a2 := Finset.card_le_card (Finset.sdiff_subset (s := c.2) (t := ρ.support))
      simp only at a1 a2 ⊢
      omega
    · exact hew d hd

end MajorityDepthThree.Exact.ENGAAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGAAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (ρ : Restriction V) (hne : ρ.support.Nonempty) (hem : Monotone ρ.extra)
    (hew : Width 3 ρ.extra) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      coverBudget (twoClauseCount (restrictCNF F ρ)) * p ^ (V \ ρ.support).card := by
  obtain ⟨h1, h2, h3⟩ := enga_restrict_props V F hv hm hw ρ hem hew
  have hsub : ρ.support ⊆ V := Finset.union_subset ρ.pos_sub ρ.neg_sub
  have hlt : (V \ ρ.support).card < V.card := by
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_pos.mpr hne
    have := Finset.card_le_card hsub
    omega
  exact hIH _ _ hlt h1 h2 h3
