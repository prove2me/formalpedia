-- Prove2me | Theorems.hex_21.hex_f2.Thm_P2M_GlobalTheory_EtC_LesFirst_cpull_zero__fb4bb4cce99a
-- name    : P2M_GlobalTheory_EtC_LesFirst_cpull_zero__fb4bb4cce99a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:32:29.275783+00:00
-- url     : https://prove2.me/theorems/21f2ece1-2c51-5111-8342-595e26b2eaf0
-- title:
--   P2 M Global Theory Et C Les First cpull zero  fb4bb4cce99a: P2 M Global Theory Et C Les First cpull zero  fb4bb4cce99a
-- statement:
--   The P2 M Global Theory Et C Les First cpull zero  fb4bb4cce99a construction uses the P2 M Global Theory Et C Les First cpull zero  fb4bb4cce99a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyLongExactFirstOfInjective.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyLongExactFirstOfInjective.lean#L33-L37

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

theorem P2M_GlobalTheory_EtC_LesFirst_cpull_zero__fb4bb4cce99a {K L I : Cx R} (n : ℤ) (x : CohomologyClass L I n) :
    cpull (0 : K ⟶ L) I n x = 0 := by sorry

alias «GlobalTheory».«EtC».«LesFirst».«cpull_zero'» := P2M_GlobalTheory_EtC_LesFirst_cpull_zero__fb4bb4cce99a
