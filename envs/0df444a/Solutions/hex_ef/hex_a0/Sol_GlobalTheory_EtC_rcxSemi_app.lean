-- Prove2me | solution 1 for GlobalTheory.EtC.rcxSemi_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T23:06:29.850292+00:00
-- url     : https://prove2.me/submissions/0bf618cb-c5aa-43be-85b8-706fc9ce9f87

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
import Definitions.hex_ce.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.EtC
theorem _root_.solution (φ : R →+* S) {K : Cx S} {J : Cx R} (m : (rcx φ).obj K ⟶ J) (U : Scheme.{0}) (s : ℤ)
    (a : Sec (K.X s) U) : (rcxSemi φ m).app U s a = Sec.map (m.f s) (show Sec ((restr φ).obj (K.X s)) U from a) := rfl
end GlobalTheory.EtC
