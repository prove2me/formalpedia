-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.gal_smul_plus_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:43.570732+00:00
-- url     : https://prove2.me/submissions/09dc6f60-2d51-4041-9722-aa3c8f0d5176

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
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
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
theorem solution (σ : Gal(PadicAlgCl p/K)) (x : BCrisPlus ℂ_[p] p) :
    σ • x = galPlus σ x := by 
  rfl
