-- Prove2me | solution 1 for GlobalTheory.T.sum_of_level_sizes_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:37.386148+00:00
-- url     : https://prove2.me/submissions/69bcd931-c19b-4173-8eaa-7ca651ee1a7f

import Mathlib
import Definitions.hex_9e.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEq
import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_fb.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEqStatement
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_CompanionTheory_RgCOBlock_SumSz_sum_sz_eq_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n M : ℕ) (lev : Fin n → ℕ), (∀ a, lev a < M) → ∑ i, sz lev M i = n := by
  first | exact @GlobalTheory.CompanionTheory.RgCOBlock.SumSz.sum_sz_eq_card | exact GlobalTheory.CompanionTheory.RgCOBlock.SumSz.sum_sz_eq_card | (intros; apply GlobalTheory.CompanionTheory.RgCOBlock.SumSz.sum_sz_eq_card <;> assumption)
end _root_.GlobalTheory.T
