-- Prove2me | Theorems.hex_37.hex_6c.Thm_P2M_Formalism_L2_Th1_B_Iso_rescale_C__552e7d8a59d7
-- name    : P2M_Formalism_L2_Th1_B_Iso_rescale_C__552e7d8a59d7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:49.88632+00:00
-- url     : https://prove2.me/theorems/376c4c9c-1664-5a66-9f87-81cacad8127f
-- title:
--   P2 M Formalism L2 Th1 B Iso rescale C  552e7d8a59d7: P2 M Formalism L2 Th1 B Iso rescale C  552e7d8a59d7
-- statement:
--   The P2 M Formalism L2 Th1 B Iso rescale C  552e7d8a59d7 construction uses the P2 M Formalism L2 Th1 B Iso rescale C  552e7d8a59d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LinearCoeffLogShiftedWeierstrass.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LinearCoeffLogShiftedWeierstrass.lean#L37-L42

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_1b.hex_bd.Thm_P2M_Formalism_L2_Th1_A_WpSh_rescale_C__e9f3bb5ac876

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
variable {K : Type} [Field K] [CharZero K]

theorem P2M_Formalism_L2_Th1_B_Iso_rescale_C__552e7d8a59d7 (a c : K) : rescale a (C c : PowerSeries K) = C c := by sorry

alias «Formalism».«L2».«Th1».«B».«Iso».«rescale_C'» := P2M_Formalism_L2_Th1_B_Iso_rescale_C__552e7d8a59d7
