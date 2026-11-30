-- Prove2me | Theorems.hex_3e.hex_5e.Thm_P2M_GlobalTheory_EtC_secMap_zero__f623c9d5b296
-- name    : P2M_GlobalTheory_EtC_secMap_zero__f623c9d5b296
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:01.526637+00:00
-- url     : https://prove2.me/theorems/3e5e2518-8f3d-519a-8e69-fb9ae5a66bea
-- title:
--   P2 M Global Theory Et C sec Map zero  f623c9d5b296: P2 M Global Theory Et C sec Map zero  f623c9d5b296
-- statement:
--   The P2 M Global Theory Et C sec Map zero  f623c9d5b296 construction uses the P2 M Global Theory Et C sec Map zero  f623c9d5b296 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendScalarsTateTwistResolutionHomExtAugmentati.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendScalarsTateTwistResolutionHomExtAugmentati.lean#L22-L24

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_52.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsTateTwistResolutionHomExtAugmentati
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

theorem P2M_GlobalTheory_EtC_secMap_zero__f623c9d5b296 {F G : Shv R} (f : F ⟶ G) {U : Scheme.{0}} :
    Sec.map f (0 : Sec F U) = 0 := by sorry

alias «GlobalTheory».«EtC».«secMap_zero'» := P2M_GlobalTheory_EtC_secMap_zero__f623c9d5b296
