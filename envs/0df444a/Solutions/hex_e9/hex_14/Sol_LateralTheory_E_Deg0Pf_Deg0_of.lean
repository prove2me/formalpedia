-- Prove2me | solution 1 for LateralTheory.E.Deg0Pf.Deg0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:16.080403+00:00
-- url     : https://prove2.me/submissions/2e72c89a-28e1-4459-9591-b4b3312c5ff1

import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
import Definitions.hex_82.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_PrimMapComp
import Theorems.hex_53.hex_fd.Thm_LateralTheory_E_Deg0Pf_exists_prim
import Theorems.hex_70.hex_ad.Thm_LateralTheory_E_Deg0Pf_prim_map_comp
import Theorems.hex_a7.hex_6c.Thm_LateralTheory_E_Deg0Pf_rL_comp
import Theorems.hex_7b.hex_4d.Thm_LateralTheory_E_Deg0Pf_rR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.AcycQAPf
open LateralTheory LateralTheory.E LateralTheory.E.Deg0Pf
namespace LateralTheory.E.Deg0Pf
theorem _root_.solution : LateralTheory.E.AcycQAPf.Deg0 := by
  intro hQ hH hL h9 q _ i S _ hS hq f g hfg c
  obtain ⟨e, he⟩ := hH h9 q i
  obtain ⟨ζ⟩ := exists_prim q S (hQ S hS).1 hq
  obtain ⟨a, b, hab⟩ := hL q S hS f g hfg ((e _ (ζ.map (algebraMap S (Localization.Away (f * g))))).symm c)
  refine ⟨e _ (ζ.map (algebraMap S (Localization.Away f))) a, e _ (ζ.map (algebraMap S (Localization.Away g))) b, ?_⟩
  rw [he, he, prim_map_comp, prim_map_comp, rL_comp, rR_comp, ← map_sub, ← hab, AddEquiv.apply_symm_apply]
end LateralTheory.E.Deg0Pf
