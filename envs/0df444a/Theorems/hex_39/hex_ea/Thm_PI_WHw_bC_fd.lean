-- Prove2me | Theorems.hex_39.hex_ea.Thm_PI_WHw_bC_fd
-- name    : PI.WHw.bC_fd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:08:19.077802+00:00
-- url     : https://prove2.me/theorems/39ea15fc-3e97-4c30-b48a-a987f4876c35
-- title:
--   WHw: b C fd
-- statement:
--   The WHw construction uses the b C fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightIrreducible/ConstructionB.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightIrreducible/ConstructionB.lean#L58-L63

import Definitions.hex_7a.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ClosedEqNablaC
import Definitions.hex_be.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_BCRowGenMonomial
import Definitions.hex_4f.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ConstructionB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WHw
open Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.REAL MvPolynomial

theorem PI.WHw.bC_fd (r n : ℕ) (ν : Fin n → ℕ) : FiniteDimensional ℂ (dualWeyl ℂ r n ν) := by sorry
