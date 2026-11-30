-- Prove2me | Theorems.hex_05.hex_bf.Thm_Formalism_MainNotions_LevelRaisingOperators_logD_uk_Wb
-- name    : Formalism.MainNotions.LevelRaisingOperators.logD_uk_Wb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:25.359514+00:00
-- url     : https://prove2.me/theorems/05bfc0e1-48cc-5194-a443-506cb58f30fb
-- title:
--   Level Raising Operators: log D uk Wb
-- statement:
--   The Level Raising Operators construction uses the log D uk Wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1058-L1069
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1058-L1069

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

theorem Formalism.MainNotions.LevelRaisingOperators.logD_uk_Wb {m : ℕ} {x : Fin m → ℂ} (hx : x ∈ OmX m) (j k : Fin m) (t : ℂ) (hne : uk k t x ≠ 0) :
    LogD (Pi.single j 1) (Pi.single j Complex.I) Complex.I (uk k t) x
      (if j = k then x k / uk k t x else 0) := by sorry
