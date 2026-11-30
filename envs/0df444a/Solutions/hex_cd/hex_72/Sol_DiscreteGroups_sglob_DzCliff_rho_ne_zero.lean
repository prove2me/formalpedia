-- Prove2me | solution 1 for DiscreteGroups.sglob.DzCliff.rho_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:11:52.299231+00:00
-- url     : https://prove2.me/submissions/6d15da7d-53c2-4e4a-8b0d-ca00916e674a

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
import Theorems.hex_a6.hex_7f.Thm_DiscreteGroups_sglob_DzCliff_rho_inv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace DiscreteGroups.sglob.DzCliff
theorem _root_.solution (ρ : Representation ℂ W V) (a : W) {v : V} (hv : v ≠ 0) : ρ a v ≠ 0 := by
  intro h
  apply hv
  rw [← rho_inv_apply ρ a v, h, map_zero]
end DiscreteGroups.sglob.DzCliff
