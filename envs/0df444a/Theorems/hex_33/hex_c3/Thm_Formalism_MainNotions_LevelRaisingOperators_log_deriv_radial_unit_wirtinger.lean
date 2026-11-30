-- Prove2me | Theorems.hex_33.hex_c3.Thm_Formalism_MainNotions_LevelRaisingOperators_log_deriv_radial_unit_wirtinger
-- name    : Formalism.MainNotions.LevelRaisingOperators.log_deriv_radial_unit_wirtinger
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:25:23.841903+00:00
-- url     : https://prove2.me/theorems/33c3a82c-799c-40a8-b6f2-b0310e4e7bf8
-- title:
--   Level Raising Operators: log deriv radial unit wirtinger
-- statement:
--   The Level Raising Operators construction uses the log deriv radial unit wirtinger property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1045-L1056
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1045-L1056

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.LevelRaisingOperators.log_deriv_radial_unit_wirtinger {m : ℕ} {x : Fin m → ℂ} (hx : x ∈ OmX m) (j k : Fin m) (t : ℂ) (hne : uk k t x ≠ 0) :
    LogD (Pi.single j 1) (Pi.single j Complex.I) (-Complex.I) (uk k t) x
      (if j = k then star (x k) / uk k t x else 0) := by sorry
