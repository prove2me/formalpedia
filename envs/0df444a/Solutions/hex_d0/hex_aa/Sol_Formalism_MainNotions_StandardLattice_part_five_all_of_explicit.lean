-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.part_five_all_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:09:24.666123+00:00
-- url     : https://prove2.me/submissions/9962bedd-4aeb-410d-9996-0e0164a94601

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_e7.hex_1d.Thm_Formalism_MainNotions_StandardLattice_part_five_bound_of_explicit
import Theorems.hex_ea.hex_c4.Thm_Formalism_MainNotions_StandardLattice_variation_bound_of_explicit
import Theorems.hex_d2.hex_dc.Thm_Formalism_MainNotions_StandardLattice_part_five_count_of_explicit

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
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY C : ℝ) (h : VandermondeCountBound D sc C0 CY)
    (hR : ∀ Δ w, DataB D sc C0 Δ w → RowsA D sc CY Δ) (hC : 11 ≤ C) (hC' : 16 + 3 * CY ≤ C) :
    Conclusion5₂ D sc C0 C :=
  ⟨part_five_bound_of_explicit D sc C0 CY C h.1 hR hC (by linarith), part_five_count_of_explicit D sc C0 CY C h.1 h.2.2.1 hR hC hC',
    variation_bound_of_explicit D sc C0 CY C h.2.2.2 hR (by linarith)⟩
end Formalism.MainNotions.StandardLattice
