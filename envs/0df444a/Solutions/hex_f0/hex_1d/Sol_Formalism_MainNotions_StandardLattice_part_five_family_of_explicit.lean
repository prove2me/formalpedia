-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.part_five_family_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:20:14.859271+00:00
-- url     : https://prove2.me/submissions/62a8d365-be4b-4a0a-acc2-1f81bfb2352e

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_d0.hex_aa.Thm_Formalism_MainNotions_StandardLattice_part_five_all_of_explicit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : FamilyVandermondeCountExplicit Fm) (hR : RowsAF Fm) : PartFiveFamilyBounds Fm := by
  intro C0
  obtain ⟨x0, hx0⟩ := h C0 C0
  obtain ⟨x1, hx1⟩ := hR C0
  refine ⟨max 11 (16 + 3 * C0), max x0 x1, fun x hx hxx i => ?_⟩
  exact part_five_all_of_explicit _ _ C0 C0 _ (hx0 x (le_trans (le_max_left _ _) hx) hxx i)
    (fun Δ w hB => hx1 x (le_trans (le_max_right _ _) hx) hxx i Δ w hB) (le_max_left _ _) (le_max_right _ _)
end Formalism.MainNotions.StandardLattice
