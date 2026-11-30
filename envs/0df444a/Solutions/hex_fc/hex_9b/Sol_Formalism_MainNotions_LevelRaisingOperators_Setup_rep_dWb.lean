-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.rep_dWb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:30:25.365905+00:00
-- url     : https://prove2.me/submissions/596f8302-7148-400b-a54d-368051be7e04

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_ca.hex_6b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_of_good
import Theorems.hex_0d.hex_ab.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_wirtBar_fun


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
open Formalism.FourierDecayAlt.R
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (k : Fin (r + 1)) : Rep S.U (wirtBar (E := E) k) (S.dWb k) := by
  have : wirtBar (E := E) k = opD (Pi.single k 1) (Pi.single k Complex.I) Complex.I := by
    funext g; exact wirtBar_fun k g
  rw [this]; exact Rep.of_good (good_opD S.isOpen _ _ _)
end Formalism.MainNotions.LevelRaisingOperators.Setup
