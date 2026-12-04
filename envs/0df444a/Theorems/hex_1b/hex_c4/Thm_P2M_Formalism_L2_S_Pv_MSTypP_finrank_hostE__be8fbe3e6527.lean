-- Prove2me | Theorems.hex_1b.hex_c4.Thm_P2M_Formalism_L2_S_Pv_MSTypP_finrank_hostE__be8fbe3e6527
-- name    : P2M_Formalism_L2_S_Pv_MSTypP_finrank_hostE__be8fbe3e6527
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:52:07.695058+00:00
-- url     : https://prove2.me/theorems/1bc4f4c1-8c5e-54b0-b53b-50b25c1702f0
-- title:
--   P2 M Formalism L2 S Pv MSTyp P finrank host E  be8fbe3e6527: P2 M Formalism L2 S Pv MSTyp P finrank host E  be8fbe3e6527
-- statement:
--   The P2 M Formalism L2 S Pv MSTyp P finrank host E  be8fbe3e6527 construction uses the P2 M Formalism L2 S Pv MSTyp P finrank host E  be8fbe3e6527 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MSTypP.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MSTypP.lean#L45-L48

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

theorem P2M_Formalism_L2_S_Pv_MSTypP_finrank_hostE__be8fbe3e6527 (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by sorry

alias «Formalism».«L2».«S».«Pv».«MSTypP».«finrank_hostE'» := P2M_Formalism_L2_S_Pv_MSTypP_finrank_hostE__be8fbe3e6527
