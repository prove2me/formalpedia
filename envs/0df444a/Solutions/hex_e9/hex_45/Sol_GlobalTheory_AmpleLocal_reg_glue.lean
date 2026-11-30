-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.reg_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:58:10.91085+00:00
-- url     : https://prove2.me/submissions/0f7f4ef3-0ce3-44ad-9754-7fa159c8baa6

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_d3.hex_43.Thm_P2M_GlobalTheory_AmpleLocal_germ_res__61d0a20b152e
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {V : Z.Opens} {F : Fn Z} (h : ∀ z ∈ V, ∃ O : Z.Opens, z ∈ O ∧ F ∈ Reg O) : F ∈ Reg V := by
  choose O hO hF using h
  let W : V → Z.Opens := fun z => O z.1 z.2 ⊓ V
  choose a ha using fun z : V => reg_mono (inf_le_left : W z ≤ _) (hF z.1 z.2)
  obtain ⟨s, hs, -⟩ := Z.sheaf.existsUnique_gluing' W V (fun i => homOfLE inf_le_right)
    (fun z hz => Opens.mem_iSup.2 ⟨⟨z, hz⟩, hO z hz, hz⟩) a
    (fun i j => sec_ext (V := W i ⊓ W j) fun z hz =>
      ((germ_res' inf_le_left _ z hz).trans (ha i z _)).trans ((germ_res' inf_le_right _ z hz).trans (ha j z _)).symm)
  refine ⟨s, fun z hz => ?_⟩
  have hm : z ∈ W ⟨z, hz⟩ := ⟨hO z hz, hz⟩
  exact (germ_res' inf_le_right s z hm).symm.trans
    ((congrArg (Z.presheaf.germ _ z hm).hom (hs ⟨z, hz⟩)).trans (ha _ z hm))
end GlobalTheory.AmpleLocal
