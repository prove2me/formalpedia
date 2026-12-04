-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.IsACrisFraction.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:09:50.51202+00:00
-- url     : https://prove2.me/submissions/c530315b-8ef8-4952-9f83-9e7bdfd21cfa

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_04.hex_38.Thm_GroundTheory_PAdicHodge_ACris_mul_ne_zero_aCris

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
namespace IsACrisFraction
theorem _root_.solution {y z : PadicAlgCl p} (hy : IsACrisFraction y) (hz : IsACrisFraction z) :
    IsACrisFraction (y - z) := by
  obtain ⟨a, b, hb, h⟩ := hy
  obtain ⟨a', b', hb', h'⟩ := hz
  refine ⟨a * b' - a' * b, b * b', mul_ne_zero_aCris hb hb', ?_⟩
  rw [map_sub, map_mul, map_mul, map_mul, map_sub, h, h']
  ring
end IsACrisFraction
end GroundTheory.PAdicHodge.ACris
