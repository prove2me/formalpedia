-- Prove2me | solution 1 for Formalism.L2.S.Pv.MSTypP.msTyp_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:09:23.28027+00:00
-- url     : https://prove2.me/submissions/6b36634d-c1d4-4255-a523-5356866d8982

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
import Definitions.hex_ec.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSOrdP
import Definitions.hex_83.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolVFinal
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_e5.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedFinal
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_bd.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSTypP
import Theorems.hex_1b.hex_d7.Thm_Formalism_L2_S_Pv_MSTypP_T_cong
import Theorems.hex_9b.hex_d3.Thm_Formalism_L2_S_Pv_MSTypP_dN_typed
import Theorems.hex_d4.hex_35.Thm_Formalism_L2_SG_Pf_NcVal_volTypV_holds
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_SG_Pf_gSplitX_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.MSTypP
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.Carrier.EnergyConst Formalism.L2.SG.Pf.Carrier.EnergyMS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.MSTypP
theorem _root_.solution : MSTyp := by
  intro D X u u' ψ hψ hstd v hv hZ
  have h := Formalism.L2.SG.Pf.NcVal.volTypV_holds X u u' ψ hψ hstd (T_cong u u') v hv
  have hN : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) = (gAt X v : ℝ) := by
    rw [(Formalism.L2.SG.Pf.gSplitX_holds X ⟨v, hv⟩).1]
  rw [dN_typed X v hv, one_pow, one_mul, hN, ← h, div_mul_cancel₀ _ hZ.ne']
end Formalism.L2.S.Pv.MSTypP
