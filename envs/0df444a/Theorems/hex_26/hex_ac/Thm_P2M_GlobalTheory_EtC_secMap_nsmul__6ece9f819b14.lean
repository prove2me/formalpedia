-- Prove2me | Theorems.hex_26.hex_ac.Thm_P2M_GlobalTheory_EtC_secMap_nsmul__6ece9f819b14
-- name    : P2M_GlobalTheory_EtC_secMap_nsmul__6ece9f819b14
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:57:05.043255+00:00
-- url     : https://prove2.me/theorems/26ac0531-12a9-5880-a8aa-ea42e2432636
-- title:
--   P2 M Global Theory Et C sec Map nsmul  6ece9f819b14: P2 M Global Theory Et C sec Map nsmul  6ece9f819b14
-- statement:
--   The P2 M Global Theory Et C sec Map nsmul  6ece9f819b14 construction uses the P2 M Global Theory Et C sec Map nsmul  6ece9f819b14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendScalarsTateTwistResolutionHomExtAugmentati.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendScalarsTateTwistResolutionHomExtAugmentati.lean#L18-L20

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

theorem P2M_GlobalTheory_EtC_secMap_nsmul__6ece9f819b14 {F G : Shv R} (f : F ⟶ G) {U : Scheme.{0}} (c : ℕ) (x : Sec F U) :
    Sec.map f (c • x) = c • Sec.map f x := by sorry

alias «GlobalTheory».«EtC».«secMap_nsmul'» := P2M_GlobalTheory_EtC_secMap_nsmul__6ece9f819b14
