-- Prove2me | Theorems.hex_39.hex_0a.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_lamC_span
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.lamC_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:54:28.330557+00:00
-- url     : https://prove2.me/theorems/390afa12-30a9-5fc4-a2fe-ef0033834858
-- title:
--   Rows Mass W: lam C span
-- statement:
--   The Rows Mass W construction uses the lam C span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordLInjective.lean#L192-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordLInjective.lean#L192-L233

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_94.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralHeckeForms
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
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
variable (D : D7)
variable {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (f : Fin D.R.rS → (VS D).V)

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.lamC_span (hf : PartnerOK D F0 f) (M : Submodule (𝓞 D.host.E) (WbQ D F0))
    (hsp : Submodule.span D.host.E (M : Set (WbQ D F0)) = ⊤) :
    Submodule.span D.host.E (lamC D F0 f M : Set (VS D).V) = ⊤ := by sorry
