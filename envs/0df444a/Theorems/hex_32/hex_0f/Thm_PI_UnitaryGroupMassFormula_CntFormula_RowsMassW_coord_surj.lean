-- Prove2me | Theorems.hex_32.hex_0f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_coord_surj
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.coord_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:57:59.897071+00:00
-- url     : https://prove2.me/theorems/320fc2a9-a640-5bc5-bcdc-6e9c6a2241e4
-- title:
--   Rows Mass W: coord surj
-- statement:
--   The Rows Mass W construction uses the coord surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/PartnerVectorExists.lean#L28-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/PartnerVectorExists.lean#L28-L64

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_eb.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.coord_surj {r : ℕ} {T : E} (F0 : FlagG S r T) :
    Function.Surjective (LinearMap.pi (fun a => S.hT (F0.e a)) : S.V →ₗ[E] (Fin r → E)) := by sorry
