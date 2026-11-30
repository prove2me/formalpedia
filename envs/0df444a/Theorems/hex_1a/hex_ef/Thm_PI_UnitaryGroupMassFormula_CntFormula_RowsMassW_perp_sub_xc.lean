-- Prove2me | Theorems.hex_1a.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_perp_sub_xc
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.perp_sub_xc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:28:36.85434+00:00
-- url     : https://prove2.me/theorems/1aef9c4a-bc17-5544-9743-5e3da20c05dc
-- title:
--   Rows Mass W: perp sub xc
-- statement:
--   The Rows Mass W construction uses the perp sub xc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L341-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L341-L357

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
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
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.perp_sub_xc {Λ : Submodule (𝓞 D.host.E) (VS D).V} {f : Fin D.R.rS → (VS D).V}
    (hs : IsSplitF F0 Λ f) {w : (VS D).V} (hw : w ∈ Λ) (hwp : w ∈ perpS (VS D) F0.X) :
    w - xcL F0 f w ∈ Λ ∧ (∀ a, (VS D).hT (F0.e a) (w - xcL F0 f w) = 0) ∧
      ∀ a, (VS D).hT (f a) (w - xcL F0 f w) = 0 := by sorry
