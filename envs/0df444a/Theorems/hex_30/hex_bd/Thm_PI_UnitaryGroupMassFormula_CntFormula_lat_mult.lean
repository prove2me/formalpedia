-- Prove2me | Theorems.hex_30.hex_bd.Thm_PI_UnitaryGroupMassFormula_CntFormula_lat_mult
-- name    : PI.UnitaryGroupMassFormula.CntFormula.lat_mult
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:54:41.366273+00:00
-- url     : https://prove2.me/theorems/30bd79b4-592e-597c-b72a-dd1c8b86eca8
-- title:
--   Cnt Formula: lat mult
-- statement:
--   The Cnt Formula construction uses the lat mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CommonMult.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CommonMult.lean#L42-L44

import Mathlib
import Definitions.hex_00.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichESymmApply
import Definitions.hex_0e.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalTheoryWindows
import Definitions.hex_8d.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CommonMult
import Theorems.hex_38.hex_94.Thm_UpperTheory_Reformulated_B_LocalTheoryWindows_lat_mult

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.lat_mult (D : Formalism.BasicNotions.D7) {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Submodule.IsLattice D.host.E Λ)
    (v : (VS D).V) : ∃ n : ℤ, n ≠ 0 ∧ (n : D.host.E) • v ∈ Λ := by sorry
