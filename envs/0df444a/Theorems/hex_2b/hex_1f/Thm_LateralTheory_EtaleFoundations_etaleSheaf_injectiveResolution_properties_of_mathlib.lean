-- Prove2me | Theorems.hex_2b.hex_1f.Thm_LateralTheory_EtaleFoundations_etaleSheaf_injectiveResolution_properties_of_mathlib
-- name    : LateralTheory.EtaleFoundations.etaleSheaf_injectiveResolution_properties_of_mathlib
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:10.886383+00:00
-- url     : https://prove2.me/theorems/2b1f47c7-4619-577c-be3d-140b40f91efd
-- title:
--   Etale Foundations: etale Sheaf injective Resolution properties of mathlib
-- statement:
--   The Etale Foundations construction uses the etale Sheaf injective Resolution properties of mathlib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L61-L63

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.ResBasicPf

theorem LateralTheory.EtaleFoundations.etaleSheaf_injectiveResolution_properties_of_mathlib : LateralTheory.EtaleFoundations.EtaleInjectiveResolutionBasicProperties := by sorry
