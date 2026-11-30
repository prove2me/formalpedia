-- Prove2me | solution 1 for Formalism.ELL.WeierstrassSeriesLimit.T_sub
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:02:16.802747+00:00
-- url     : https://prove2.me/submissions/a5ae9515-b45b-4c2f-a399-0d71f9e2ba5b

import Definitions.hex_e6.hex_f7.Def_Formalism_EllipticTorsion_WChordSeries
import Definitions.hex_c6.hex_d5.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.WeierstrassSeriesLimit
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace Formalism.ELL.WeierstrassSeriesLimit
theorem _root_.solution (a b : PowerSeries R) : T W a - T W b = (a - b) * E W a b := by
  simp only [T, E]
  ring
end Formalism.ELL.WeierstrassSeriesLimit
