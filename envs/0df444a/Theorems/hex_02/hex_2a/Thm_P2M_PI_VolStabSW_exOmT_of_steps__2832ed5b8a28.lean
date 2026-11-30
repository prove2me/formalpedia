-- Prove2me | Theorems.hex_02.hex_2a.Thm_P2M_PI_VolStabSW_exOmT_of_steps__2832ed5b8a28
-- name    : P2M_PI_VolStabSW_exOmT_of_steps__2832ed5b8a28
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:48.672729+00:00
-- url     : https://prove2.me/theorems/022ae752-5971-5225-a382-95fe4666e5ae
-- title:
--   P2 M PI Vol Stab SW ex Om T of steps  2832ed5b8a28: P2 M PI Vol Stab SW ex Om T of steps  2832ed5b8a28
-- statement:
--   The P2 M PI Vol Stab SW ex Om T of steps  2832ed5b8a28 construction uses the P2 M PI Vol Stab SW ex Om T of steps  2832ed5b8a28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/ExOmTOfSteps.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/ExOmTOfSteps.lean#L19-L21

import Mathlib
import Definitions.hex_d7.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocExOf
import Definitions.hex_2c.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_PosNear
import Definitions.hex_f4.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FibFour
import Definitions.hex_e2.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensFibInf
import Definitions.hex_17.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensFibV
import Definitions.hex_48.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExOmTOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain

theorem P2M_PI_VolStabSW_exOmT_of_steps__2832ed5b8a28 (hI : FibInfEx) (hV : FibVEx) (hU : SdUniq) (hDI : DensFibInf)
    (hDV : DensFibV) (hR : RestrProd) : ExOmT := by sorry

alias «PI».«VolStabSW».«exOmT_of_steps'» := P2M_PI_VolStabSW_exOmT_of_steps__2832ed5b8a28
