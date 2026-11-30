-- Prove2me | Theorems.hex_34.hex_a4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_prod_absNorm_pow
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.prod_absNorm_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:28:32.700058+00:00
-- url     : https://prove2.me/theorems/34a45cd5-78b5-593a-bb1c-e5ee0ada8a58
-- title:
--   Rows Mass W: prod abs Norm pow
-- statement:
--   The Rows Mass W construction uses the prod abs Norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L65-L77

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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.prod_absNorm_pow {T : ℕ} (hT : 0 < T) :
    ∏ P ∈ (nfT F T).toFinset, (Ideal.absNorm P : ℝ) ^ (vT F T P) = (T : ℝ) ^ finrank ℚ F := by sorry
