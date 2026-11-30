-- Prove2me | Theorems.hex_1c.hex_bf.Thm_GlobalTheory_EtC_SchCls_map_units_smul
-- name    : GlobalTheory.EtC.SchCls.map_units_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:16:05.838136+00:00
-- url     : https://prove2.me/theorems/1cbf2b1e-3755-506e-bfcc-4d976589447a
-- title:
--   Sch Cls: map units smul
-- statement:
--   The Sch Cls construction uses the map units smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchClsCocycleSec.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchClsCocycleSec.lean#L34-L36

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SchCls
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.SchCls.map_units_smul {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (u : ℤˣ) (y : Sec F U) :
    Sec.map φ (u • y) = u • Sec.map φ y := by sorry
