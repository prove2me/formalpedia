-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.convergesAt_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:35:19.307439+00:00
-- url     : https://prove2.me/submissions/4ea3024d-1468-49b2-aff7-99bf16e6e4d4

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_25.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
variable {f g : Robba K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution (hf : ConvergesAt f.coeff ρ) : ConvergesAt (-f).coeff ρ := hf.neg
end GroundTheory.PAdicHodge.Robba
