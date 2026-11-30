-- Prove2me | Theorems.hex_2c.hex_c4.Thm_GlobalTheory_T_isIdeleTranslateIntegral_additive_total_properties
-- name    : GlobalTheory.T.isIdeleTranslateIntegral_additive_total_properties
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:25:05.945816+00:00
-- url     : https://prove2.me/theorems/2cc4dbf1-d6c8-58da-b03b-c512f4738d42
-- title:
--   T: is Idele Translate Integral additive total properties
-- statement:
--   The T construction uses the is Idele Translate Integral additive total properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIdeleTranslateIntegralAdditiveTotalPropertiesStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIdeleTranslateIntegralAdditiveTotalPropertiesStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdeleTranslateIntegralAdditiveTotalProperties
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdeleTranslateIntegralAdditiveTotalPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIdeleTranslateIntegral_additive_total_properties : ∀ (K : Type) [Field K] [NumberField K] (t : (Af K)ˣ), (∀ x x' y y' : K, Tr t x x' → Tr t y y' → Tr t (x - y) (x' - y')) ∧ (∀ (a x x' : K), IsIntegral ℤ a → Tr t x x' → Tr t (a * x) (a * x')) ∧ (∀ x : K, ∃ x', Tr t x x') ∧ (∀ x' : K, ∃ x, Tr t x x') := by sorry
