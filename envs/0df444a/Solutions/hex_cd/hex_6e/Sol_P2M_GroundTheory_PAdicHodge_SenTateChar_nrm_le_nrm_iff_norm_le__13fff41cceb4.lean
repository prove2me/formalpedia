-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_le_nrm_iff_norm_le__13fff41cceb4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:46:29.010663+00:00
-- url     : https://prove2.me/submissions/5318ad13-d85b-4fa6-91a6-4b6dc7d1c8fb

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Theorems.hex_18.hex_32.Thm_GroundTheory_PAdicHodge_nrm_le_nrm_iff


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
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (x y : PadicAlgCl p) : nrm K x ≤ nrm K y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [nrm_le_nrm_iff, vle_iff_norm_le]
end GroundTheory.PAdicHodge.SenTateChar
