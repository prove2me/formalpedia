-- Prove2me | Theorems.hex_14.hex_af.Thm_GlobalTheory_EtC_chosenInjectiveResolutionEtaleSheaf_exactAt_ne_zero
-- name    : GlobalTheory.EtC.chosenInjectiveResolutionEtaleSheaf_exactAt_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:16.188775+00:00
-- url     : https://prove2.me/theorems/14afe9ae-58fa-59a0-b0fb-3f385ee587dc
-- title:
--   Et C: chosen Injective Resolution Etale Sheaf exact At ne zero
-- statement:
--   The Et C construction uses the chosen Injective Resolution Etale Sheaf exact At ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafSectionsExact.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafSectionsExact.lean#L36-L39

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_62.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExact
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

theorem GlobalTheory.EtC.chosenInjectiveResolutionEtaleSheaf_exactAt_ne_zero (R : Type) [CommRing R] (F : Shv R) (n : ℤ) (hn : n ≠ 0) : (res R F).ExactAt n := by sorry
