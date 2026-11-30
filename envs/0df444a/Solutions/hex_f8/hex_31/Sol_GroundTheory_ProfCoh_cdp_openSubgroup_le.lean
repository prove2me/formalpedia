-- Prove2me | solution 1 for GroundTheory.ProfCoh.cdp_openSubgroup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:51.456275+00:00
-- url     : https://prove2.me/submissions/5f9ca810-9220-4e29-8c04-4d2c68dd8170

import Mathlib
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Theorems.hex_92.hex_52.Thm_GroundTheory_ProfCoh_isAddTorsion_coind
import Theorems.hex_22.hex_3c.Thm_GroundTheory_ProfCoh_cdp_le_iff
import Theorems.hex_f9.hex_b2.Thm_GroundTheory_ProfCoh_primaryComponent_cohomology_eq_bot_of_cdp_lt
import Theorems.hex_52.hex_ea.Thm_GroundTheory_ProfCoh_primaryComponent_eq_bot_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (p : ℕ) (U : OpenSubgroup G) : cdp p (U : Subgroup G) ≤ cdp p G := by
  rw [cdp_le_iff]
  intro B _ hB q hq
  have h0 := primaryComponent_cohomology_eq_bot_of_cdp_lt (Rep.coind (U : Subgroup G).subtype B)
    (isAddTorsion_coind U B hB) hq
  rw [primaryComponent_eq_bot_iff] at h0 ⊢
  rintro x ⟨k, hk⟩
  have hy : (shapiroIso U B q).inv.hom x = 0 := h0 _ ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  rw [← Iso.inv_hom_id_apply (shapiroIso U B q) x, hy, map_zero]
end GroundTheory.ProfCoh
