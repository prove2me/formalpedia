-- Prove2me | Theorems.hex_43.hex_68.Thm_GlobalTheory_T_le_of_injOn_differentiableOn_complex
-- name    : GlobalTheory.T.le_of_injOn_differentiableOn_complex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:41:18.047053+00:00
-- url     : https://prove2.me/theorems/43688247-d6d6-5c6e-89f6-5eadedaca7c8
-- title:
--   T: le of inj On differentiable On complex
-- statement:
--   The T construction uses the le of inj On differentiable On complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplex
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_b5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.le_of_injOn_differentiableOn_complex : ∀ (d d' : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → (Fin d' → ℂ)), IsOpen U → U.Nonempty → DifferentiableOn ℂ f U → Set.InjOn f U → d ≤ d' := by sorry
