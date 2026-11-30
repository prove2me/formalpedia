-- Prove2me | Theorems.hex_20.hex_c7.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_size_le_one
-- name    : Formalism.FourierDecayAlt.P.OneLevelCoefficients.size_le_one
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:20:28.443132+00:00
-- url     : https://prove2.me/theorems/20c78736-9c98-44ab-9e9c-72d544be3bbf
-- title:
--   One Level Coefficients: size le one
-- statement:
--   The One Level Coefficients construction uses the size le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneLevelCoefficients.lean#L198-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneLevelCoefficients.lean#L198-L204

import Definitions.hex_31.hex_97.Def_Formalism_HermitianCurvature_StatementTB
import Definitions.hex_24.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.OneLevelCoefficients
open Formalism.FourierDecayAlt.TB Finset
open scoped ComplexOrder
variable {E W : Type} [Field E]

theorem Formalism.FourierDecayAlt.P.OneLevelCoefficients.size_le_one (D : Data E W) (Θ : ℝ) (hΘ : 1 ≤ Θ) (hS : D.SizesBelow Θ) :
    ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ D.r + 2 → D.vol b s ≤ 1 := by sorry
