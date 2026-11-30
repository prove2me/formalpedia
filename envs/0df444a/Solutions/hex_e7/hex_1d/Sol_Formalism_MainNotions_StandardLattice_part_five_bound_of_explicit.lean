-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.part_five_bound_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:20.411577+00:00
-- url     : https://prove2.me/submissions/cd42ce63-3e5c-481a-bca1-f55a364d113a

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_StandardLattice_scale_one_le_L
import Theorems.hex_97.hex_63.Thm_Formalism_MainNotions_StandardLattice_lowB_le_lowS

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
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY C : ℝ) (h : Conclusion5Sharp D sc C0 CY)
    (hR : ∀ Δ w, DataB D sc C0 Δ w → RowsA D sc CY Δ) (hC : 11 ≤ C) (hC' : 15 + 3 * CY ≤ C) :
    Conclusion5 D sc C0 C := by
  intro Δ w hB u
  obtain ⟨h1, h2⟩ := h Δ w ⟨hB, hR Δ w hB⟩ u
  have hL := scale_one_le_L sc
  refine ⟨le_trans (lowB_le_lowS D sc C w hC) h1, le_trans h2 ?_⟩
  have hm : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have : (15 + 3 * CY) * (D.R.m * sc.L) ≤ C * (D.R.m * sc.L) :=
    mul_le_mul_of_nonneg_right hC' (by positivity)
  nlinarith
end Formalism.MainNotions.StandardLattice
