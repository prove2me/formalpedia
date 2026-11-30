-- Prove2me | Theorems.hex_0e.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_giso_ok
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.giso_ok
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:48.147503+00:00
-- url     : https://prove2.me/theorems/0ef43de1-f305-5ead-8519-932637508993
-- title:
--   Rows Mass W: giso ok
-- statement:
--   The Rows Mass W construction uses the giso ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L133-L139

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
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
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.giso_ok {Λ : Submodule (𝓞 D.host.E) (VS D).V} {g : Fin D.R.rS → (VS D).V} (hok : AggOK F0 Λ g)
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) (t : 𝓞 D.host.E) : AggOK F0 Λ (giso F0 g (t : D.host.E)) := by sorry
