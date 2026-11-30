-- Prove2me | Theorems.hex_39.hex_71.Thm_LateralTheory_EtaleFoundations_ResBasicPf_mono
-- name    : LateralTheory.EtaleFoundations.ResBasicPf.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:57.606179+00:00
-- url     : https://prove2.me/theorems/3971765c-f45c-5386-8123-c37a3362ada3
-- title:
--   Res Basic Pf: mono
-- statement:
--   The Res Basic Pf construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L33-L36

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
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResBasicPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.ResBasicPf.mono (F : Shv R) : Mono (resι R F) := by sorry
