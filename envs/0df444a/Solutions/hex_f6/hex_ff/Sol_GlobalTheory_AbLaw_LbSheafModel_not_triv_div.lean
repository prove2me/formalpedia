-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.not_triv_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:34:58.550658+00:00
-- url     : https://prove2.me/submissions/76255561-257a-481a-8afe-525870645cd0

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_28.hex_15.Thm_GlobalTheory_AbLaw_LbSheafModel_bijective_app
import Theorems.hex_1a.hex_8a.Thm_GlobalTheory_AbLaw_lbSheaf_triv_div_iff
import Theorems.hex_42.hex_8d.Thm_GlobalTheory_LB_SheafModel_coord_independent
import Theorems.hex_96.hex_96.Thm_GlobalTheory_LB_SheafModel_negOne_isLB
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_LB_SheafModel_subsingleton_negOne
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
theorem _root_.solution :
    ¬ Triv (LB.div (SheafModel.negOne R) (GlobalTheory.ProjSpace.O1 R 1)) := by
  rw [lbSheaf.triv_div_iff (GlobalTheory.ProjSpace.O1_isLB R 1) (SheafModel.negOne_isLB R)]
  rintro ⟨e⟩
  have := SheafModel.subsingleton_negOne R
  have := (bijective_app e ⊤).1.subsingleton
  exact one_ne_zero (SheafModel.coord_independent R 1 0 (this.elim _ _)).1
end GlobalTheory.AbLaw.LbSheafModel
