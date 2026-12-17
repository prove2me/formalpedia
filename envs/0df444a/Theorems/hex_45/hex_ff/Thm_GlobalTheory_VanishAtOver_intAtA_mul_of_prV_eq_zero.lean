-- Prove2me | Theorems.hex_45.hex_ff.Thm_GlobalTheory_VanishAtOver_intAtA_mul_of_prV_eq_zero
-- name    : GlobalTheory.VanishAtOver.intAtA_mul_of_prV_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:32:44.117216+00:00
-- url     : https://prove2.me/theorems/45ffa2a7-0c37-5578-9d55-6d3b7f7355a6
-- title:
--   Vanish At Over: int At A mul of pr V eq zero
-- statement:
--   The Vanish At Over construction uses the int At A mul of pr V eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtAdeleMulOfPlaceComponentEqZero.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtAdeleMulOfPlaceComponentEqZero.lean#L10-L19

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrime
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtAdeleMulOfPlaceComponentEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.VanishAtOver

theorem GlobalTheory.VanishAtOver.intAtA_mul_of_prV_eq_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (Q : HeightOneSpectrum (𝓞 E)), Formalism.L2.Col.IsOver v Q →
    ∀ a : TensorProduct F E (FiniteAdeleRing (𝓞 F) F), Formalism.UG.prV (E := E) v a = 0 →
    ∀ c : E, Formalism.L2.Col.IntAtA (F := F) Q (Formalism.L2.Col.iA F E c * a) := by sorry
