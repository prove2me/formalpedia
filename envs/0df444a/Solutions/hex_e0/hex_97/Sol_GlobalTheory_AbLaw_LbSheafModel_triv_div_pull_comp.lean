-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.triv_div_pull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:56.693894+00:00
-- url     : https://prove2.me/submissions/e0eee46d-ae83-491b-aebe-72a4c76938af

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_1a.hex_8a.Thm_GlobalTheory_AbLaw_lbSheaf_triv_div_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution {X'' : Scheme.{0}} {M : LB X} (hM : M.IsLB) (π : X' ⟶ X)
    (ρ : X'' ⟶ X') : Triv (LB.div ((M.pull π).pull ρ) (M.pull (ρ ≫ π))) :=
  (lbSheaf.triv_div_iff (LB.isLB_pull hM _) (LB.isLB_pull (LB.isLB_pull hM _) _)).2
    ⟨(lbSheaf.pullbackIso hM _).symm ≪≫ ((Scheme.Modules.pullbackComp ρ π).app _).symm ≪≫
      (Scheme.Modules.pullback ρ).mapIso (lbSheaf.pullbackIso hM π) ≪≫
      lbSheaf.pullbackIso (LB.isLB_pull hM π) ρ⟩
end GlobalTheory.AbLaw.LbSheafModel
