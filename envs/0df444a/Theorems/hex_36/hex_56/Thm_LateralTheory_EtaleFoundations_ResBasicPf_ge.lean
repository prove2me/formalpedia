-- Prove2me | Theorems.hex_36.hex_56.Thm_LateralTheory_EtaleFoundations_ResBasicPf_ge
-- name    : LateralTheory.EtaleFoundations.ResBasicPf.ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:54.755138+00:00
-- url     : https://prove2.me/theorems/3656875a-e0a8-4a0e-9e2a-23bd677283a5
-- title:
--   Res Basic Pf: ge
-- statement:
--   The Res Basic Pf construction uses the ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L27-L28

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

theorem LateralTheory.EtaleFoundations.ResBasicPf.ge (F : Shv R) : (res R F).IsStrictlyGE 0 := by sorry
