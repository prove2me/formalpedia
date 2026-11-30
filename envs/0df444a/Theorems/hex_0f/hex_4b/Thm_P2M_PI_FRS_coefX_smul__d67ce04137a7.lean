-- Prove2me | Theorems.hex_0f.hex_4b.Thm_P2M_PI_FRS_coefX_smul__d67ce04137a7
-- name    : P2M_PI_FRS_coefX_smul__d67ce04137a7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:59.584523+00:00
-- url     : https://prove2.me/theorems/0f4b170f-5d92-4b1b-9cda-2091259c87d1
-- title:
--   P2 M PI FRS coef X smul  d67ce04137a7: P2 M PI FRS coef X smul  d67ce04137a7
-- statement:
--   The P2 M PI FRS coef X smul  d67ce04137a7 construction uses the P2 M PI FRS coef X smul  d67ce04137a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L25-L29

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

theorem P2M_PI_FRS_coefX_smul__d67ce04137a7 (F : FlagG S r T) (a : E) (x : S.V) (k : Fin r) (hx : x ∈ F.X) :
    F.coefX (a • x) k = a * F.coefX x k := by sorry

alias «PI».«FRS».«coefX_smul'» := P2M_PI_FRS_coefX_smul__d67ce04137a7
