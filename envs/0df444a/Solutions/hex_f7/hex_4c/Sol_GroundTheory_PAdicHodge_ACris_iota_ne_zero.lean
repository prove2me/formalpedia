-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iota_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:48:25.801483+00:00
-- url     : https://prove2.me/submissions/152ebb9d-412c-4ef4-988c-2b1ca7e7f7f2

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective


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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {b : ACris ℂ_[p] p} (hb : b ≠ 0) : iota ℂ_[p] p b ≠ 0 :=
  fun h => hb (iota_injective (by rw [h, map_zero]))
end GroundTheory.PAdicHodge.ACris
