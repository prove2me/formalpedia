-- Prove2me | solution 1 for OAI.GreedyPacking.exists_packing
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T20:12:11.316968+00:00
-- url     : https://prove2.me/submissions/a928a887-d715-44c3-92b8-f20416676e1a

import Mathlib
import Definitions.hex_0b.hex_00.Def_CriticalZ3
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_CriticalZ3_Basic
import Definitions.hex_59.hex_02.Def_OAI_Probability_CriticalZ3_ProductCylinder
import Definitions.hex_c7.hex_38.Def_OAI_Probability_CriticalZ3_Symmetry
import Definitions.hex_82.hex_3b.Def_OAI_Probability_CriticalZ3_QuarterFaces
import Definitions.hex_29.hex_59.Def_OAI_Probability_CriticalZ3_Resampling
import Definitions.hex_b6.hex_ae.Def_OAI_Probability_CriticalZ3_HyperedgeComparison
import Definitions.hex_1a.hex_ef.Def_OAI_Probability_CriticalZ3_LatticeGraph
import Definitions.hex_55.hex_67.Def_OAI_Probability_CriticalZ3_BoxGeometry
import Definitions.hex_02.hex_29.Def_OAI_Probability_CriticalZ3_LatticePaths
import Definitions.hex_fc.hex_d7.Def_OAI_Probability_CriticalZ3_EntryLayers
import Definitions.hex_98.hex_2d.Def_OAI_Probability_CriticalZ3_SeedTrials
import Definitions.hex_8e.hex_08.Def_OAI_Probability_CriticalZ3_Conditioning
import Definitions.hex_1b.hex_00.Def_OAI_Probability_CriticalZ3_ConditionalQuality
import Definitions.hex_b3.hex_6b.Def_OAI_Probability_CriticalZ3_TrialCounts
import Definitions.hex_c4.hex_76.Def_OAI_Probability_CriticalZ3_ShellProbability
import Definitions.hex_8d.hex_7d.Def_OAI_Probability_CriticalZ3_SeedQuality
import Definitions.hex_d7.hex_6d.Def_OAI_Probability_CriticalZ3_Scales
import Definitions.hex_a1.hex_ae.Def_OAI_Probability_CriticalZ3_Relay
import Definitions.hex_5c.hex_78.Def_OAI_Probability_CriticalZ3_RelayProbability
import Definitions.hex_69.hex_b1.Def_OAI_Probability_CriticalZ3_FiniteTrails
import Definitions.hex_ba.hex_d1.Def_OAI_Probability_CriticalZ3_PlanarBoundary
import Definitions.hex_1e.hex_d7.Def_OAI_Probability_CriticalZ3_Matching

open OAI
universe uAlpha uE uV
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators Matrix
open Classical
variable {α : Type uAlpha}


theorem solution (t : Finset α) (R : α → α → Prop)
    (hrefl : ∀ a ∈ t, R a a) (hsym : ∀ a ∈ t, ∀ b ∈ t, R a b → R b a)
    (M : ℕ) (hM : ∀ a ∈ t, (t.filter (R a)).card ≤ M) :
    ∃ s : Finset α, s ⊆ t ∧ (s : Set α).Pairwise (fun a b => ¬R a b) ∧ t.card ≤ M*s.card := by
  classical
  induction h : t.card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp at h; omega⟩
    · set t' := t.filter (fun b => ¬ R a b) with ht'
      have hcard : (t.filter (R a)).card + t'.card = t.card :=
        Finset.card_filter_add_card_filter_not _
      have hlt : t'.card < n := by
        have : 0 < (t.filter (R a)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hrefl a ha⟩⟩
        omega
      have ht't : t' ⊆ t := Finset.filter_subset _ _
      obtain ⟨s', hs't', hs'p, hs'c⟩ := ih _ hlt t'
        (fun b hb => hrefl b (ht't hb))
        (fun b hb c hc => hsym b (ht't hb) c (ht't hc))
        (fun b hb => (Finset.card_le_card (Finset.filter_subset_filter _ ht't)).trans (hM b (ht't hb)))
        rfl
      have haS : a ∉ s' := by
        intro has
        have := (Finset.mem_filter.mp (hs't' has)).2
        exact this (hrefl a ha)
      refine ⟨insert a s', Finset.insert_subset ha (hs't'.trans ht't), ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine Set.Pairwise.insert hs'p (fun b hb _ => ⟨?_, ?_⟩)
        · exact (Finset.mem_filter.mp (hs't' hb)).2
        · intro hba
          exact (Finset.mem_filter.mp (hs't' hb)).2 (hsym b (ht't (hs't' hb)) a ha hba)
      · rw [Finset.card_insert_of_notMem haS]
        have := hM a ha
        nlinarith

