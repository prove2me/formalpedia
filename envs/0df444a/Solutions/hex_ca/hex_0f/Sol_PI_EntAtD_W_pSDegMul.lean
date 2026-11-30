-- Prove2me | solution 1 for PI.EntAtD.W.pSDegMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:41:17.373151+00:00
-- url     : https://prove2.me/submissions/31f3c9fe-f2ae-4ad4-a0f3-3d45507c49b9

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_f6.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_SDegMul
import Theorems.hex_be.hex_81.Thm_PI_EntAtD_W_symbol_degree_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
namespace PI.EntAtD.W
theorem _root_.solution : PSDegMul := by
  intro A _ ι d f g k l hf hg
  exact symbol_degree_mul d (k + l) k l f g rfl hf hg
end PI.EntAtD.W
