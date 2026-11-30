-- Prove2me | Theorems.hex_46.hex_08.Thm_GlobalTheory_CompanionTheory_ZuckWedge_okWedge
-- name    : GlobalTheory.CompanionTheory.ZuckWedge.okWedge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:17.634456+00:00
-- url     : https://prove2.me/theorems/4608f9d8-56c3-5a60-8a44-f5009ae93683
-- title:
--   Zuck Wedge: ok Wedge
-- statement:
--   The Zuck Wedge construction uses the ok Wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExteriorPowerIntegral.lean#L21-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExteriorPowerIntegral.lean#L21-L55

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_5c.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExteriorPowerIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZuckWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.ZuckWedge.okWedge : OKWedge := by sorry
