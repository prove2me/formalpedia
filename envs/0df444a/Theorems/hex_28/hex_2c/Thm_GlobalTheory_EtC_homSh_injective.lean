-- Prove2me | Theorems.hex_28.hex_2c.Thm_GlobalTheory_EtC_homSh_injective
-- name    : GlobalTheory.EtC.homSh_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:59.251428+00:00
-- url     : https://prove2.me/theorems/282c1766-ccda-475b-9e30-1f42d6c5a0be
-- title:
--   Et C: hom Sh injective
-- statement:
--   The Et C construction uses the hom Sh injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveEtaleSheafOfLinearMapsFromModule.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveEtaleSheafOfLinearMapsFromModule.lean#L8-L19

import Mathlib
import Definitions.hex_1c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSheafHomLinearMapsSheafCurryEquivStatement
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_a4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafOfLinearMapsFromModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.homSh_injective (R : Type) [CommRing R] (J : Shv R) [Injective J] (M : ModuleCat.{1} (ULift.{1} R)) [Projective M] :
    Injective ((homSh J).obj (op M)) := by sorry
