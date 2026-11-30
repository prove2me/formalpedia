-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.red_p_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:23.380689+00:00
-- url     : https://prove2.me/submissions/a27b6c57-32df-44fd-a60f-a9292eed200a

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
variable {e : ℕ}
omit [Fintype ι]
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution (x : ι → 𝕎 k) : red ((p : 𝕎 k) • x) = 0 := by
  funext i
  simp [red, ← WittVector.constantCoeff_apply]
end GroundTheory.PAdicHodge.WittLift
