-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.typedAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:09:32.390351+00:00
-- url     : https://prove2.me/submissions/a9c6c287-e839-4e5b-840a-f8d4b73c134c

import Definitions.hex_34.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXTyped
import Definitions.hex_6c.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXHaarPos
import Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Definitions.hex_64.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxDone
import Definitions.hex_9d.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCountStepOfModels
import Definitions.hex_de.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptedBasisEveryPlace
import Definitions.hex_82.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelClauseAdaptedBasis
import Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
import Definitions.hex_4b.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HModelAllOf
import Definitions.hex_e0.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSIdx
import Theorems.hex_03.hex_07.Thm_Formalism_L2_SG_Pf_MassDataX_sTypIdx_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_97.hex_d7.Thm_Formalism_L2_SG_Pf_MassDataX_typedAll_of_idx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution : Formalism.L2.SG.PoincareAmplitudeLowerBounds.TypedAll := typedAll_of_idx sTypIdx_holds
end Formalism.L2.SG.Pf.MassDataX
