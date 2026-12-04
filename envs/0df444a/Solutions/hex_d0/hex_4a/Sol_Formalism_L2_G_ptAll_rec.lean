-- Prove2me | solution 1 for Formalism.L2.G.ptAll_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:13.565289+00:00
-- url     : https://prove2.me/submissions/c35ab71b-8a77-4bb6-aa54-7f39d2825759

import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Theorems.hex_08.hex_d4.Thm_Formalism_L2_G_bc_reGL
import Theorems.hex_c9.hex_4d.Thm_Formalism_L2_G_reGL_mem_UPts
import Theorems.hex_11.hex_11.Thm_Formalism_L2_G_comp_re
import Theorems.hex_a1.hex_af.Thm_Formalism_L2_G_mem_awayP_iff
import Theorems.hex_df.hex_43.Thm_Formalism_L2_G_locGood_locAt
import Theorems.hex_a6.hex_27.Thm_Formalism_L2_G_Cmp_gramN_zero
import Theorems.hex_78.hex_ce.Thm_Formalism_L2_G_ptAll_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)
set_option maxHeartbeats 4000000
namespace Formalism.L2.G
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (hU : SameUloc X T u) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E) :
    PtAll ((T u).cls0).lev (D.gat u w hg) (locAt X u w hg B) ((T u).cls0).y := by
  refine ptAll_of (locGood_locAt X u w hg B) _ _ fun x => ?_
  obtain ⟨i, γ, k, hγ, hk, hkU, e⟩ := comp_re (rank_eq_first_level D.R) D.sp.cm.sig D.sp.gram0 _ (gramN_zero D) (X.g u w hg).yG
    (Formalism.L2.Herm.awayFrom₂ (X.lev0 u) (D.what₂.places.resChar w)) (X.g u w hg).yG_bij.2 x
  refine ⟨i, γ, reGL (rank_eq_first_level D.R) _ k, hγ, reGL_mem_UPts (rank_eq_first_level D.R) D.sp.cm.sig D.sp.gram0 _ (gramN_zero D) _ _ hkU, e,
    fun w' hw' => ?_⟩
  rw [bc_reGL, hU w']
  exact Subgroup.mem_map.2 ⟨_, ((mem_awayP_iff _ _ k).1 hk).2 w' hw', rfl⟩
end Formalism.L2.G
