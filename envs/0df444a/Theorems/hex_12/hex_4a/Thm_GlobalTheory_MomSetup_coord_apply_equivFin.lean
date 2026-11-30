-- Prove2me | Theorems.hex_12.hex_4a.Thm_GlobalTheory_MomSetup_coord_apply_equivFin
-- name    : GlobalTheory.MomSetup.coord_apply_equivFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:15:27.304263+00:00
-- url     : https://prove2.me/theorems/124a223c-2313-4a53-aad1-c42e1bf4ba56
-- title:
--   Mom Setup: coord apply equiv Fin
-- statement:
--   The Mom Setup construction uses the coord apply equiv Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsAnalyticSetupPeriodLatticePair.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsAnalyticSetupPeriodLatticePair.lean#L39-L42

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAnalyticSetupPeriodLatticePair
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomSetup
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.MomSetup.coord_apply_equivFin (z : VC D N N') (x : Ix D N N') :
    coord D N N' z (Fintype.equivFin (Ix D N N') x) = z x.1 x.2.1 x.2.2 := by sorry
