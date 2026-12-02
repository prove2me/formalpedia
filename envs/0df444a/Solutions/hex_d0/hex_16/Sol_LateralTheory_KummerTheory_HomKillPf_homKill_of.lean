-- Prove2me | solution 1 for LateralTheory.KummerTheory.HomKillPf.homKill_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:16:47.147491+00:00
-- url     : https://prove2.me/submissions/726c0176-9b2c-45c8-8e25-dc3e0dc599b6

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_40.hex_0d.Def_Development_EtaleCohomology_KummerTheory_HomKillPf
import Theorems.hex_7f.hex_98.Thm_LateralTheory_KummerTheory_HomKillPf_cover_mem
import Theorems.hex_cc.hex_c5.Thm_LateralTheory_KummerTheory_HomKillPf_inj_app
import Theorems.hex_83.hex_60.Thm_LateralTheory_KummerTheory_HomKillPf_sec_eq_zero
import Theorems.hex_88.hex_91.Thm_LateralTheory_KummerTheory_HomKillPf_nsmul_app
import Theorems.hex_12.hex_78.Thm_LateralTheory_KummerTheory_HomKillPf_comp_sec
import Theorems.hex_58.hex_d4.Thm_LateralTheory_KummerTheory_HomKillPf_nat_sec
import Theorems.hex_4d.hex_76.Thm_LateralTheory_KummerTheory_HomKillPf_hom_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.HomKillPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ] {S : Scheme.{0}}
namespace LateralTheory.KummerTheory.HomKillPf
theorem _root_.solution : HomKill := by
  intro Λ _ S C N j hloc
  rw [← cancel_epi (C.homologyπ j), comp_zero, Preadditive.comp_nsmul, Category.comp_id]
  apply hom_eq_zero
  intro U z
  rw [nsmul_app]
  have hx : ((C.d j (j + 1)).hom.app (op U)).hom ((C.iCycles j).hom.app (op U) |>.hom z) = 0 := by
    rw [← comp_sec, C.iCycles_d]; rfl
  choose V g hg y hy using hloc U _ hx
  apply sec_eq_zero _ _ (Sieve.ofArrows V g) (cover_mem V g hg)
  rintro W f ⟨Y, h, _, ⟨u⟩, rfl⟩
  rw [op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  convert map_zero ((C.homology j).obj.map h.op).hom
  rw [map_nsmul, ← nat_sec, ← map_nsmul]
  have key : N • ((C.cycles j).obj.map (g u).op).hom z = ((C.toCycles (j - 1) j).hom.app (op (V u))).hom (y u) := by
    apply inj_app (C.iCycles j)
    rw [← comp_sec, C.toCycles_i, hy u, map_nsmul, nat_sec]
  rw [key, ← comp_sec, C.toCycles_comp_homologyπ]; rfl
end LateralTheory.KummerTheory.HomKillPf
