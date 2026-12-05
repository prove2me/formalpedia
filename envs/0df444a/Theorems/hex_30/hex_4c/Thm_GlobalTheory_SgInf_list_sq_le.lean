-- Prove2me | Theorems.hex_30.hex_4c.Thm_GlobalTheory_SgInf_list_sq_le
-- name    : GlobalTheory.SgInf.list_sq_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:52:59.427874+00:00
-- url     : https://prove2.me/theorems/304cc7d1-9d51-5f89-a954-a0097791e343
-- title:
--   Sg Inf: list sq le
-- statement:
--   The Sg Inf construction uses the list sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BoundedEquivariantMapSmoothContinuousSeminormBou.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BoundedEquivariantMapSmoothContinuousSeminormBou.lean#L25-L43

import Mathlib
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevInequalityAtIdentityBesselModelUnitaryGroStatement
import Definitions.hex_ee.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoAverageL2CompactStatement
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BallMeanContinuousLinearFunctionalStatement
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothFunctionalOrbitSmoothVectorStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompactStatement
import Definitions.hex_ff.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousLimitUniformCauchyStatement
import Definitions.hex_28.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BoundedEquivariantMapSmoothContinuousSeminormBou
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf

theorem GlobalTheory.SgInf.list_sq_le {ι : Type} (c : ℝ) (hc : 0 ≤ c) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (l : List ι) :
    (l.map fun w => 2 * ENNReal.ofReal (c * a w ^ 2)).sum ≤
      ENNReal.ofReal (2 * c * (l.map a).sum ^ 2) := by sorry
