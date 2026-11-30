-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.reg_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:09:43.695611+00:00
-- url     : https://prove2.me/submissions/e0de24f3-3eb9-4f2b-ad24-05803ca23bf4

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AmpleLocal_pb_apply
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_AmpleLocal_mem_reg_iff
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_AmpleLocal_pb_inj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable (h : Y ⟶ Z) [IsOpenImmersion h]
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {V : Y.Opens} {F : Fn Z} (hF : pb h F ∈ Reg V) : F ∈ Reg (h ''ᵁ V) := by
  obtain ⟨a, ha⟩ := mem_reg_iff.1 hF
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (h.appIso V).hom).2 a
  refine mem_reg_iff.2 ⟨b, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine pb_inj h (F := fun z => gs (𝟙 Z) z _ b) (Eq.trans ?_ (ha y hy))
  rw [pb_apply, ← gs_stalkMap h y _ (h.apply_mem_image_iff.2 hy), h.appIso_hom']
  exact ((gs_appLE h _ _ _ (𝟙 Y) y hy b).trans (by rw [Category.id_comp])).symm
end GlobalTheory.AmpleLocal
