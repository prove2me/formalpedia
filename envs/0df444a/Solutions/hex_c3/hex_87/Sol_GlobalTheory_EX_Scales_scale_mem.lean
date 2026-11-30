-- Prove2me | solution 1 for GlobalTheory.EX.Scales.scale_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:11.609528+00:00
-- url     : https://prove2.me/submissions/cffa0016-caeb-4fdf-9514-5f5f88bbb5c7

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions
open GlobalTheory.EX.Scales
variable {la : ℝ}
namespace GlobalTheory.EX.Scales
theorem _root_.solution (S : Scales la) {x eps : ℝ} (hx : 1 < x) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hw : x ∈ S.Win) :
    S.Mem (S.scale x eps hx h0 h1) := ⟨rfl, hw⟩
end GlobalTheory.EX.Scales
