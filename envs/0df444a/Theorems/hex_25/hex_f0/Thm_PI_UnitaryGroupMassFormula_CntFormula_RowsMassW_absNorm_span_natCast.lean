-- Prove2me | Theorems.hex_25.hex_f0.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_absNorm_span_natCast
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.absNorm_span_natCast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:20.726131+00:00
-- url     : https://prove2.me/theorems/25f06bd4-a6cc-5a79-89f7-dc407721fb11
-- title:
--   Rows Mass W: abs Norm span nat Cast
-- statement:
--   The Rows Mass W construction uses the abs Norm span nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L58-L63

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
variable {F : Type} [Field F] [NumberField F]

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.absNorm_span_natCast (T : ℕ) :
    Ideal.absNorm (Ideal.span {((T : ℕ) : 𝓞 F)}) = T ^ finrank ℚ F := by sorry
