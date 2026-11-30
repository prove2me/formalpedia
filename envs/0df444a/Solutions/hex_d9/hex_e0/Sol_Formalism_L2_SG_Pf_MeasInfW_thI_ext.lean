-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.thI_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:42.546197+00:00
-- url     : https://prove2.me/submissions/ad11da67-32a3-41a7-b48f-f83e3d1f2e3b

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_53.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ContinuousEvI
import Theorems.hex_b4.hex_92.Thm_Formalism_L2_SG_Pf_MeasInfW_thI_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (y y' : TI I) (h : ∀ v, thI I v y = thI I v y') : y = y' :=
  sub_eq_zero.1 (thI_inj I _ fun v => by rw [map_sub, h v, sub_self])
end Formalism.L2.SG.Pf.MeasInfW
