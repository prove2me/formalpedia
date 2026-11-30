-- Prove2me | Theorems.hex_2c.hex_a0.Thm_P2M_PI_FRS_coefX_add__adac2393e2a6
-- name    : P2M_PI_FRS_coefX_add__adac2393e2a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:30:44.945658+00:00
-- url     : https://prove2.me/theorems/2ca00e00-932d-476b-8535-977bf7187a1e
-- title:
--   P2 M PI FRS coef X add  adac2393e2a6: P2 M PI FRS coef X add  adac2393e2a6
-- statement:
--   The P2 M PI FRS coef X add  adac2393e2a6 construction uses the P2 M PI FRS coef X add  adac2393e2a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L19-L23

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem P2M_PI_FRS_coefX_add__adac2393e2a6 (F : FlagG S r T) (x y : S.V) (k : Fin r) (hx : x ∈ F.X) (hy : y ∈ F.X) :
    F.coefX (x + y) k = F.coefX x k + F.coefX y k := by sorry

alias «PI».«FRS».«coefX_add'» := P2M_PI_FRS_coefX_add__adac2393e2a6
