-- Prove2me | Theorems.hex_1a.hex_5d.Thm_LateralTheory_EtaleFoundations_etale_injective_resolution_degree_zero_injective
-- name    : LateralTheory.EtaleFoundations.etale_injective_resolution_degree_zero_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:52.518657+00:00
-- url     : https://prove2.me/theorems/1a5db563-abbb-524d-8ce6-e9ee80079abb
-- title:
--   Etale Foundations: etale injective resolution degree zero injective
-- statement:
--   The Etale Foundations construction uses the etale injective resolution degree zero injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleInjectiveResolutionDegreeZeroInjective.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleInjectiveResolutionDegreeZeroInjective.lean#L6-L8

import Definitions.hex_bf.hex_66.Def_Development_EtaleCohomology_TateTwists_EtaleTwistExtendsThroughMonoToResolutionZero
import Definitions.hex_5d.hex_ba.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionDegreeZeroInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_injective_resolution_degree_zero_injective (q : ℕ) (F : Shv (ZMod q)) : Injective ((res _ F).X 0) := by sorry
