-- Prove2me | Theorems.hex_0b.hex_15.Thm_PI_SzCt_UnitaryGroupMassFormula_cloudRows_le
-- name    : PI.SzCt.UnitaryGroupMassFormula.cloudRows_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:27:29.364843+00:00
-- url     : https://prove2.me/theorems/0b15f993-be2e-561f-bce6-2d366134d6f8
-- title:
--   Unitary Group Mass Formula: cloud Rows le
-- statement:
--   The Unitary Group Mass Formula construction uses the cloud Rows le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/FirstCoordinateLeThreeScale.lean#L161-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/FirstCoordinateLeThreeScale.lean#L161-L174

import Definitions.hex_34.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_Development
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Definitions.hex_b9.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_FirstCoordinateLeThreeScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.UnitaryGroupMassFormula
open PI.SzCt.W

theorem PI.SzCt.UnitaryGroupMassFormula.cloudRows_le (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) :
    ∑ i ∈ Finset.range (D.R.k - 1), DV.nuRow D u j τ (i + 1) ≤
      ((D.R.k : ℝ) - 1) * (L.Sc + DV.wSz D j τ) := by sorry
