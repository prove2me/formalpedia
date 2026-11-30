-- Prove2me | solution 1 for PI.Residue.vfac_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T10:12:47.801532+00:00
-- url     : https://prove2.me/submissions/f5fc24f3-d045-4e63-8e48-4dbfe261c2b8

import Mathlib
import Definitions.hex_03.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_UnitPreserving
import Definitions.hex_19.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_BoxEqConvexBodyLT
import Definitions.hex_8f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_UnitMulDetNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace NumberField.Units MeasureTheory
open scoped ENNReal Classical Pointwise
noncomputable section
open PI PI.Residue
variable (K : Type) [Field K] [NumberField K]
namespace PI.Residue
theorem _root_.solution : vfac K ≠ 0 := by
  unfold vfac
  refine mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ ?_)
  exact_mod_cast NNReal.pi_ne_zero
end PI.Residue
