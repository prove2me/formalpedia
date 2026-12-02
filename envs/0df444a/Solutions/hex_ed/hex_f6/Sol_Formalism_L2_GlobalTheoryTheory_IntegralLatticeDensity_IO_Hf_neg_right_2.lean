-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:28.033027+00:00
-- url     : https://prove2.me/submissions/ea49eabc-4dd4-45a7-88a9-e2fa5486455c

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Theorems.hex_17.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_zero_right
import Theorems.hex_27.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
theorem _root_.solution (T : Tor D) (x y : VC D N N') : Hf D T x (-y) = -Hf D T x y := by
  have h := Hf_add_right T x y (-y)
  rw [add_neg_cancel, Hf_zero_right] at h
  linear_combination -h
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
