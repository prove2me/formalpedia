-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restricted_bounds_weaken_from_eight_to_seven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:38:54.753563+00:00
-- url     : https://prove2.me/submissions/f79278f6-b6c4-4fe1-8928-c1f398a0ebb6

import Definitions.hex_a9.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromSevenToSix
import Definitions.hex_f5.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemLevelsIff
import Definitions.hex_a6.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromEightToSeven
import Theorems.hex_c9.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono
import Theorems.hex_b6.hex_94.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restBCdim_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen8E D) : RestOpen7E D :=
  thr_mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hP Ckap Cs CM hCM X hA hH => by
    obtain ⟨a, b, c, d⟩ := hP Ckap Cs CM hCM X hA hH
    exact ⟨restBCdim_of C0 CE1 CE2 X a, b, c, d⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
