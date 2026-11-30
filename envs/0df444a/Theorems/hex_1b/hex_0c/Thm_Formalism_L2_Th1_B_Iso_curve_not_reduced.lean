-- Prove2me | Theorems.hex_1b.hex_0c.Thm_Formalism_L2_Th1_B_Iso_curve_not_reduced
-- name    : Formalism.L2.Th1.B.Iso.curve_not_reduced
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:45:19.850948+00:00
-- url     : https://prove2.me/theorems/1b0c300c-2823-526d-bbe7-6e99cd7692dd
-- title:
--   Iso: curve not reduced
-- statement:
--   The Iso construction uses the curve not reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LinearCoeffLogShiftedWeierstrass.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LinearCoeffLogShiftedWeierstrass.lean#L13-L22

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Iso
open PowerSeries
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)

theorem Formalism.L2.Th1.B.Iso.curve_not_reduced : NotReduce := by sorry
