-- Prove2me | Theorems.hex_0a.hex_d3.Thm_LateralTheory_EtaleFoundations_etale_sheaf_short_complex_exact_iff_local_lifts_holds
-- name    : LateralTheory.EtaleFoundations.etale_sheaf_short_complex_exact_iff_local_lifts_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:03.392391+00:00
-- url     : https://prove2.me/theorems/0ad32764-6a6b-50a3-8f80-6c81ea0c69a2
-- title:
--   Etale Foundations: etale sheaf short complex exact iff local lifts holds
-- statement:
--   The Etale Foundations construction uses the etale sheaf short complex exact iff local lifts holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafShortComplexExactIffLocalLiftsHolds.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafShortComplexExactIffLocalLiftsHolds.lean#L71-L73

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_28.hex_6d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocalLiftsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.etale_sheaf_short_complex_exact_iff_local_lifts_holds : LateralTheory.EtaleFoundations.EtaleSheafShortComplexExactIffLocallyLifts := by sorry
