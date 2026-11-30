-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.longElt_eq_permGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:50.640844+00:00
-- url     : https://prove2.me/submissions/cd79b86a-0dd9-424e-baf6-3e0dec681fe0

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Theorems.hex_71.hex_24.Thm_P2M_DiscreteGroups_sglob_DzFp_rev_eq_iff__9120976d3c2f
import Theorems.hex_d4.hex_af.Thm_DiscreteGroups_sglob_DzRed_val_longElt
import Theorems.hex_d0.hex_61.Thm_GroundTheory_Automorphic_permGL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution (n : ℕ) : longElt n k = GroundTheory.Automorphic.permGL k Fin.revPerm := by
  ext i j
  rw [GroundTheory.Automorphic.permGL_apply, val_longElt, Fin.revPerm_apply]
  exact if_congr (rev_eq_iff' j i) rfl rfl
end DiscreteGroups.sglob.DzFp
