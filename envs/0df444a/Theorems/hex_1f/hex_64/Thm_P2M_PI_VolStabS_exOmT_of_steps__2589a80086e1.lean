-- Prove2me | Theorems.hex_1f.hex_64.Thm_P2M_PI_VolStabS_exOmT_of_steps__2589a80086e1
-- name    : P2M_PI_VolStabS_exOmT_of_steps__2589a80086e1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:37.442437+00:00
-- url     : https://prove2.me/theorems/1f640f2e-e558-52b5-9c97-5fe9b8cf0e1f
-- title:
--   P2 M PI Vol Stab S ex Om T of steps  2589a80086e1: P2 M PI Vol Stab S ex Om T of steps  2589a80086e1
-- statement:
--   The P2 M PI Vol Stab S ex Om T of steps  2589a80086e1 construction uses the P2 M PI Vol Stab S ex Om T of steps  2589a80086e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExOmTOfSteps.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExOmTOfSteps.lean#L19-L21

import Mathlib
import Definitions.hex_08.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocExOf
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
import Definitions.hex_d6.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibInf
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_35.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExOmTOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain

theorem P2M_PI_VolStabS_exOmT_of_steps__2589a80086e1 (hI : FibInfEx) (hV : FibVEx) (hU : SdUniq) (hDI : DensFibInf)
    (hDV : DensFibV) (hR : RestrProd) : ExOmT := by sorry

alias «PI».«VolStabS».«exOmT_of_steps'» := P2M_PI_VolStabS_exOmT_of_steps__2589a80086e1
