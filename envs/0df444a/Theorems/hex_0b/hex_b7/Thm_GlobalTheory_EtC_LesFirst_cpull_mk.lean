-- Prove2me | Theorems.hex_0b.hex_b7.Thm_GlobalTheory_EtC_LesFirst_cpull_mk
-- name    : GlobalTheory.EtC.LesFirst.cpull_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:28.637245+00:00
-- url     : https://prove2.me/theorems/0bb7b043-93f8-53c0-9e7c-89a5e5c9b950
-- title:
--   Les First: cpull mk
-- statement:
--   The Les First construction uses the cpull mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyLongExactFirstOfInjective.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyLongExactFirstOfInjective.lean#L25-L26

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_64.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainShortExactOfInjectiveTerms
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjective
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LesFirst
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.LesFirst.cpull_mk {K L I : Cx R} (φ : K ⟶ L) {n : ℤ} (z : Cocycle L I n) :
    cpull φ I n (CohomologyClass.mk z) = CohomologyClass.mk (zcomp (Cocycle.ofHom φ) z (zero_add n)) := by sorry
