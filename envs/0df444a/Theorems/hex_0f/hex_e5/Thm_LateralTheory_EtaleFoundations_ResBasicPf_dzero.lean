-- Prove2me | Theorems.hex_0f.hex_e5.Thm_LateralTheory_EtaleFoundations_ResBasicPf_dzero
-- name    : LateralTheory.EtaleFoundations.ResBasicPf.dzero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:56.939704+00:00
-- url     : https://prove2.me/theorems/0fe570fc-0dea-5c32-b746-8c85f7fb34ae
-- title:
--   Res Basic Pf: dzero
-- statement:
--   The Res Basic Pf construction uses the dzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L38-L43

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

theorem LateralTheory.EtaleFoundations.ResBasicPf.dzero (F : Shv R) : resι R F ≫ (res R F).d 0 1 = 0 := by sorry
