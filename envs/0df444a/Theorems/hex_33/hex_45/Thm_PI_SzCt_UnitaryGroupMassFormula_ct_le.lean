-- Prove2me | Theorems.hex_33.hex_45.Thm_PI_SzCt_UnitaryGroupMassFormula_ct_le
-- name    : PI.SzCt.UnitaryGroupMassFormula.ct_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:51:20.478743+00:00
-- url     : https://prove2.me/theorems/3345245a-30c9-5864-a552-7c60cfb3ba69
-- title:
--   Unitary Group Mass Formula: ct le
-- statement:
--   The Unitary Group Mass Formula construction uses the ct le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/SzCtOf.lean#L9-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/SzCtOf.lean#L9-L83

import Definitions.hex_34.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_Development
import Definitions.hex_27.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_SzCtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzCt PI.SzCt.UnitaryGroupMassFormula
open Formalism.BasicNotions Formalism.MainNotions.G

theorem PI.SzCt.UnitaryGroupMassFormula.ct_le (hA : RowA) (hB : RowB) (hC : RowC) (hS : SizeFacts) (hP : PlaceFacts)
    (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hx : 3 ≤ L.sc.x) (hSz : Formalism.MainNotions.SizesAt L)
    (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (u : D.what₂.Word) (t : HH D) :
    ctD D u j t ≤ (if t ∈ D.host.TT then 2 * L.sc.b else 0) + 4 * (D.R.k : ℝ) * L.sc.b' := by sorry
