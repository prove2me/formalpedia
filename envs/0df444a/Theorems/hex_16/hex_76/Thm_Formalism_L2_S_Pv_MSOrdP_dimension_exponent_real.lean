-- Prove2me | Theorems.hex_16.hex_76.Thm_Formalism_L2_S_Pv_MSOrdP_dimension_exponent_real
-- name    : Formalism.L2.S.Pv.MSOrdP.dimension_exponent_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:23.607908+00:00
-- url     : https://prove2.me/theorems/16765193-3501-5cf7-9467-1fb0d7f678a0
-- title:
--   MSOrd P: dimension exponent real
-- statement:
--   The MSOrd P construction uses the dimension exponent real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MSOrdP.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MSOrdP.lean#L25-L30

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdFull
import Definitions.hex_c4.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValDiffProd
import Definitions.hex_ec.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSOrdP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.MSOrdP
open Formalism.L2.SG.LocVol Formalism.L2.SG.Pf.Carrier.EnergyConst Formalism.L2.SG.Pf.Carrier.EnergyMS
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.S.Pv.MSOrdP.dimension_exponent_real (D : D7) : ((e1 D : ℕ) : ℝ) =
    ((D.R.rS : ℝ) + 1) * (8 * (D.R.rS : ℝ) ^ 2 + 10 * D.R.rS + 3) / 3 := by sorry
