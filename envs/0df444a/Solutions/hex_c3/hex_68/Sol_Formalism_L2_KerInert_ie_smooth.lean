-- Prove2me | solution 1 for Formalism.L2.KerInert.ie_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:35.879079+00:00
-- url     : https://prove2.me/submissions/7a1d94c4-db14-4297-99a6-45125168ae4b

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.KerInert
theorem _root_.solution {G : VC D N N' → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (n : ℕ) : ContDiff ℂ n G :=
  contDiffOn_univ.1 (hG.contDiffOn uniqueDiffOn_univ)
end Formalism.L2.KerInert
