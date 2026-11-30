-- Prove2me | Theorems.hex_30.hex_a9.Thm_GlobalTheory_EtC_ConeRes_cone_isKInjective
-- name    : GlobalTheory.EtC.ConeRes.cone_isKInjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:09.066372+00:00
-- url     : https://prove2.me/theorems/30a93753-bc22-58b0-aee5-fc046aacd21f
-- title:
--   Cone Res: cone is KInjective
-- statement:
--   The Cone Res construction uses the cone is KInjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactMappingConeResolutionHomotopyEquiv.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactMappingConeResolutionHomotopyEquiv.lean#L56-L64

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
import Definitions.hex_b6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeRes
variable {C : Type*} [Category C] [Abelian C]
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.ConeRes.cone_isKInjective {F G : Shv R} (φ : F ⟶ G) : (mappingCone (resMap R φ)).IsKInjective := by sorry
