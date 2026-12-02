-- Prove2me | Theorems.hex_34.hex_4d.Thm_P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_sub_one_sub_le__4525134a16a2
-- name    : P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_sub_one_sub_le__4525134a16a2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:26:39.861762+00:00
-- url     : https://prove2.me/theorems/344d737f-0b4f-57e9-a27e-9b8e066adf5f
-- title:
--   P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm exp sub one sub le  4525134a16a2: P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm exp sub one sub le  4525134a16a2
-- statement:
--   The P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm exp sub one sub le  4525134a16a2 construction uses the P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm exp sub one sub le  4525134a16a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L51-L59

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

theorem P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_sub_one_sub_le__4525134a16a2 (x : 𝔸) (hx : ‖x‖ ≤ 1) : ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by sorry

alias «PI».«IwaMeasEx».«Gauge».«ZetaZeros».«norm_exp_sub_one_sub_le'» := P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_sub_one_sub_le__4525134a16a2
