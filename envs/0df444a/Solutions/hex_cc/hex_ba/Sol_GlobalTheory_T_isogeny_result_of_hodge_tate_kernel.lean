-- Prove2me | solution 1 for GlobalTheory.T.isogeny_result_of_hodge_tate_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:40:43.168852+00:00
-- url     : https://prove2.me/submissions/fc189f25-193d-4595-a335-80f0496ec5af

import Mathlib
import Definitions.hex_dd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernel
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernelStatement
import Theorems.hex_50.hex_42.Thm_GlobalTheory_HalfGeo_Iso_isoSt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HalfGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : IntSt → LinSt → GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → IsoSt := by
  first | exact @GlobalTheory.HalfGeo.Iso.isoSt_of | exact GlobalTheory.HalfGeo.Iso.isoSt_of | (intros; apply GlobalTheory.HalfGeo.Iso.isoSt_of <;> assumption)
end _root_.GlobalTheory.T
