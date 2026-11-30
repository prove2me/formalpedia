-- Prove2me | Theorems.hex_19.hex_7e.Thm_GlobalTheory_CompanionTheory_WtLinkPf_wtLink
-- name    : GlobalTheory.CompanionTheory.WtLinkPf.wtLink
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:24:46.15475+00:00
-- url     : https://prove2.me/theorems/197e0462-2451-470f-a7bf-8698cf4f9f37
-- title:
--   Wt Link Pf: wt Link
-- statement:
--   The Wt Link Pf construction uses the wt Link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasDerivAtExpMul.lean#L139-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasDerivAtExpMul.lean#L139-L208

import Mathlib
import Definitions.hex_4b.hex_9a.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_CapelliDeterminantBlockProduct
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_08.hex_a8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasDerivAtExpMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WtLinkPf
open PI.UpqRep
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WtLinkPf.wtLink : CompanionTheory.D.DSIC.WtLink := by sorry
