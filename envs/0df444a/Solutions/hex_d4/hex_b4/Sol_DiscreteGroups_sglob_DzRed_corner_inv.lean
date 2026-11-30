-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.corner_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:36.887138+00:00
-- url     : https://prove2.me/submissions/c9faac41-d8c7-4a34-93e7-da173c2d31b1

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Theorems.hex_76.hex_5d.Thm_DiscreteGroups_sglob_DzRed_corner_mul
import Theorems.hex_2b.hex_ca.Thm_DiscreteGroups_sglob_DzRed_corner_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {m : ℕ} (x : GL (Fin m) R) : corner x⁻¹ = (corner x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← corner_mul, inv_mul_cancel, corner_one])
end DiscreteGroups.sglob.DzRed
