-- Prove2me | Theorems.hex_03.hex_d6.Thm_GlobalTheory_CompanionTheory_RgCOBlock_exists_linear_factors_indexed
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.exists_linear_factors_indexed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:49.07903+00:00
-- url     : https://prove2.me/theorems/03d61a51-084c-596e-8ceb-cf5032a415d7
-- title:
--   Rg COBlock: exists linear factors indexed
-- statement:
--   The Rg COBlock construction uses the exists linear factors indexed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CapelliPolynomialPermutationMatch.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CapelliPolynomialPermutationMatch.lean#L11-L40

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_58.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPermOfCapPEq
import Definitions.hex_13.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatch
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock
open Finset Polynomial

theorem GlobalTheory.CompanionTheory.RgCOBlock.exists_linear_factors_indexed {ι : Type} [DecidableEq ι] (F : Finset ι) :
    ∀ P : ℂ[X], P.Monic → P.natDegree = F.card → ∃ r : ι → ℂ, P = ∏ a ∈ F, (X - C (r a)) := by sorry
