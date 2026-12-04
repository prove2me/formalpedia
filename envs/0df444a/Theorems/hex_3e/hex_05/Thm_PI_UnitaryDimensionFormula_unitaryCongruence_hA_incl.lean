-- Prove2me | Theorems.hex_3e.hex_05.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_incl
-- name    : PI.UnitaryDimensionFormula.unitaryCongruence.hA_incl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:08:13.317837+00:00
-- url     : https://prove2.me/theorems/3e057f62-e6b8-5525-b861-2df752d08137
-- title:
--   unitary Congruence: h A incl
-- statement:
--   The unitary Congruence construction uses the h A incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L175-L180

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_e7.hex_b7.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)

theorem PI.UnitaryDimensionFormula.unitaryCongruence.hA_incl (x y : Fin I.n → I.E) : hA I (incl I x) (incl I y) =
    Formalism.UG.inclE (F := I.F) (Af I.F) (Formalism.UG.hform (starRingEnd I.E) I.J x y) := by sorry
