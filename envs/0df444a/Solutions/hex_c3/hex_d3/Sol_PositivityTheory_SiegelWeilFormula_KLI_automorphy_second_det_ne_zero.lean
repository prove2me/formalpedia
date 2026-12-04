-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.automorphy_second_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:49:23.568316+00:00
-- url     : https://prove2.me/submissions/0e06e171-295e-48ab-90e5-991dd7280300

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Theorems.hex_7a.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_det_ne_zero_of_im

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (g : GR n) : (u2 (mR g)).det ≠ 0 := fun h0 =>
  automorphy_det_ne_zero_of_im g (-Complex.I) (by norm_num [Complex.ext_iff]) (by rw [u2, ← neg_smul] at h0; exact h0)
end PositivityTheory.SiegelWeilFormula.KLI
