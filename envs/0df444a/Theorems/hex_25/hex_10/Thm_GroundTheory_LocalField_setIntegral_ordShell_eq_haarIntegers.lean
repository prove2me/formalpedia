-- Prove2me | Theorems.hex_25.hex_10.Thm_GroundTheory_LocalField_setIntegral_ordShell_eq_haarIntegers
-- name    : GroundTheory.LocalField.setIntegral_ordShell_eq_haarIntegers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:41:36.796892+00:00
-- url     : https://prove2.me/theorems/2510bb4d-3be7-44b1-a29b-55017b00afd8
-- title:
--   Local Field: set Integral ord Shell eq haar Integers
-- statement:
--   The Local Field construction uses the set Integral ord Shell eq haar Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaEpsilon.lean#L263-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaEpsilon.lean#L263-L289

import Mathlib
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]

theorem GroundTheory.LocalField.setIntegral_ordShell_eq_haarIntegers (F : K → ℂ) (m : ℤ) :
    ∫ u in ordShell K m, F u ∂multHaar K =
      (((multHaarConst K).toReal * (residueCard K : ℝ) ^ m : ℝ) : ℂ) *
        ∫ x in (valBall K m : Set K) \ valBall K (m + 1), F x ∂haarIntegers K := by sorry
