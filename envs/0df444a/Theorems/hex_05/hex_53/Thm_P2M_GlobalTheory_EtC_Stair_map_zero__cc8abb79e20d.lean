-- Prove2me | Theorems.hex_05.hex_53.Thm_P2M_GlobalTheory_EtC_Stair_map_zero__cc8abb79e20d
-- name    : P2M_GlobalTheory_EtC_Stair_map_zero__cc8abb79e20d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:42.792584+00:00
-- url     : https://prove2.me/theorems/0553a02e-64aa-55b5-b787-8a9c865c969a
-- title:
--   P2 M Global Theory Et C Stair map zero  cc8abb79e20d: P2 M Global Theory Et C Stair map zero  cc8abb79e20d
-- statement:
--   The P2 M Global Theory Et C Stair map zero  cc8abb79e20d construction uses the P2 M Global Theory Et C Stair map zero  cc8abb79e20d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L27-L28

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_54.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleComplexStaircaseLocallyExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Stair

theorem P2M_GlobalTheory_EtC_Stair_map_zero__cc8abb79e20d {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} :
    Sec.map φ (0 : Sec F U) = 0 := by sorry

alias «GlobalTheory».«EtC».«Stair».«map_zero'» := P2M_GlobalTheory_EtC_Stair_map_zero__cc8abb79e20d
