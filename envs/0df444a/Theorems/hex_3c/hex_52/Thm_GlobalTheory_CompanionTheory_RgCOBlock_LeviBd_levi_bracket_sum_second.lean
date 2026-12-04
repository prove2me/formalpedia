-- Prove2me | Theorems.hex_3c.hex_52.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_levi_bracket_sum_second
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.levi_bracket_sum_second
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:37.359787+00:00
-- url     : https://prove2.me/theorems/3c5229a6-8aee-50fe-bac0-cbc02cb6a44f
-- title:
--   Levi Bd: levi bracket sum second
-- statement:
--   The Levi Bd construction uses the levi bracket sum second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L227-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L227-L273

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {p q : Fin n}

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.levi_bracket_sum_second (hm : Monotone lev) (hpq : lev p = lev q) {a b : Pos n} (ha : inU lev a) (hb : inU lev b) (m : Pos n) :
    ∑ j : Pos n, tc a j m * adC p q b j = cZ p q a b m - cY p q a b m := by sorry
