-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.cf_R0V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:09.713543+00:00
-- url     : https://prove2.me/submissions/e993dad1-c113-411f-9812-01f1de1a6178

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_c1.hex_53.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_mulE
import Theorems.hex_78.hex_0f.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_wirtBar
import Theorems.hex_91.hex_23.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_vvV
import Theorems.hex_72.hex_8a.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_hDr
import Theorems.hex_d2.hex_04.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_hdivGG
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub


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
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
  {f : (Fin (r + 1) → ℂ) → ℂ}
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (hf : S.HO f) (Y : ℂ) : CommF S.U f (Formalism.MainNotions.S.LevR.weightedMirrorLevelOperator r S.T S.T' S.hs Y) :=
  (CommF.mulF (S.hDr.mul S.hGG)).comp
    (((((S.cf_wirtBar hf (Fin.last r)).sub (CommF.mulE S.hs_sm)).sub
      (CommF.mulF (S.hdivGG (Y - 1 / 2) 1))).comp
        (S.cf_vvV hf Y r le_rfl 0)).add (S.cf_vvV hf Y r le_rfl 1))
end Formalism.MainNotions.LevelRaisingOperators.Setup
