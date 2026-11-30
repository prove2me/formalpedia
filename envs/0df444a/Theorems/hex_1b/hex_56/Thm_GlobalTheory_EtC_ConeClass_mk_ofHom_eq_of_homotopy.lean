-- Prove2me | Theorems.hex_1b.hex_56.Thm_GlobalTheory_EtC_ConeClass_mk_ofHom_eq_of_homotopy
-- name    : GlobalTheory.EtC.ConeClass.mk_ofHom_eq_of_homotopy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:38:31.095732+00:00
-- url     : https://prove2.me/theorems/1b56bf99-6773-5473-b645-e2274c6b17bc
-- title:
--   Cone Class: mk of Hom eq of homotopy
-- statement:
--   The Cone Class construction uses the mk of Hom eq of homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeShortExactAugmentationClassEq.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeShortExactAugmentationClassEq.lean#L52-L55

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_cc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIsoStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_90.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeShortExactAugmentationClassEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeClass
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.ConeClass.mk_ofHom_eq_of_homotopy {K L : Cx R} (f g : K ⟶ L) (h : Homotopy f g) :
    CohomologyClass.mk (Cocycle.ofHom f) = CohomologyClass.mk (Cocycle.ofHom g) := by sorry
