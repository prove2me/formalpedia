-- Prove2me | Theorems.hex_44.hex_f9.Thm_Formalism_L2_SG_Pf_DstarIdxPf_lIdx_mul
-- name    : Formalism.L2.SG.Pf.DstarIdxPf.lIdx_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:49:29.639616+00:00
-- url     : https://prove2.me/theorems/44f9fc27-3253-5eda-8cd2-04c8ce9f2206
-- title:
--   Dstar Idx Pf: l Idx mul
-- statement:
--   The Dstar Idx Pf construction uses the l Idx mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DstarIdxPf.lean#L146-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DstarIdxPf.lean#L146-L166

import Mathlib
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DstarIdxPf
open MeasureTheory Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets PI.MassDataKppVolLemmas
open scoped ENNReal
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)

theorem Formalism.L2.SG.Pf.DstarIdxPf.lIdx_mul (p : TypX X) (hR : MassDataIdxSteps.StRed X p) (hI : MassDataIdxSteps.StImA X hb p) :
    lIdx X hb p * (nnC D.R.rS D.R.k (gOf p) * ukC D.R.k (gOf p)) = ggC D.R.rS D.R.k (gOf p) := by sorry
