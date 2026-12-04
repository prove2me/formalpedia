-- Prove2me | Theorems.hex_38.hex_8a.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lF_lift
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.lF_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:50.326698+00:00
-- url     : https://prove2.me/theorems/388a5178-e3ae-50cc-8c29-2457f9fbed30
-- title:
--   Levi Bd: l F lift
-- statement:
--   The Levi Bd construction uses the l F lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L87-L91

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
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

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.lF_lift (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (T : Module.End ℂ V) :
    (lF E p q * (lift n T : Module.End ℂ (Cn n V)) - (lift n T : Module.End ℂ (Cn n V)) * lF E p q : Module.End ℂ (Cn n V)) =
      lift n (E p q * T - T * E p q) := by sorry
