-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.not_triv_pull_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:49.640831+00:00
-- url     : https://prove2.me/submissions/512353d4-461e-45ba-93f6-541ffe356f76

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_AbLaw_lbSheaf_triv_pull_iff
import Theorems.hex_02.hex_11.Thm_GlobalTheory_LB_SheafModel_not_exists_gen
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open Geo.Tor
variable (R : Type) [CommRing R] [IsDomain R]
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution : ¬ Triv ((GlobalTheory.ProjSpace.O1 R 1).pull (𝟙 _)) := by
  rw [lbSheaf.triv_pull_iff (GlobalTheory.ProjSpace.O1_isLB R 1)]
  rintro ⟨e⟩
  exact SheafModel.not_exists_gen R ((lbSheaf.triv_iff (GlobalTheory.ProjSpace.O1_isLB R 1)).2
    ⟨((Scheme.Modules.pullbackId _).app _).symm ≪≫ e⟩)
end GlobalTheory.AbLaw.LbSheafModel
