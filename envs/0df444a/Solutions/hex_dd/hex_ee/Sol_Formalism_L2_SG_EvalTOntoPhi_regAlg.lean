-- Prove2me | solution 1 for Formalism.L2.SG.EvalTOntoPhi.regAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:19:48.636763+00:00
-- url     : https://prove2.me/submissions/5d495dc7-88a9-4e44-9583-c4e7c39a8bb6

import Mathlib
import Definitions.hex_bd.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoEqv
import Definitions.hex_11.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOnto
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_2c.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoPhi
import Theorems.hex_ee.hex_ac.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_sf
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_d6.hex_3d.Thm_Formalism_L2_SG_Closed_UnimodGf_holds
import Theorems.hex_60.hex_71.Thm_Formalism_L2_SG_Pf_reg_alg
import Theorems.hex_22.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.Theta Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTOntoPhi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.EvalTOntoPhi
theorem _root_.solution : (∀ a b, X.B.R (a * b) = (X.B.R a).comp (X.B.R b)) ∧ X.B.R 1 = 1 ∧ ∀ a F, ‖X.B.R a F‖ = ‖F‖ := by
  have := X.B.sf
  have := X.B.haar
  exact Formalism.L2.SG.Pf.reg_alg Formalism.L2.SG.Closed.UnimodGf_holds X.B.I X.B.μf X.B.fund X.B.fund_spec X.B.R X.B.R_spec
end Formalism.L2.SG.EvalTOntoPhi
