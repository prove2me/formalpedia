-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:07:53.811327+00:00
-- url     : https://prove2.me/submissions/ddf2e2f9-e837-4f2c-af2f-01303d700b25

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_7b.hex_70.Thm_GlobalTheory_ProjVar_Var_interOn_eq_multiDiff
import Theorems.hex_f9.hex_01.Thm_GlobalTheory_bwdDiff_apply
import Theorems.hex_65.hex_58.Thm_GlobalTheory_multiDiff_cons
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (C : Y.Cl) (Δ : Y.Dv) : Y.deg C Δ = Y.chiOn C 0 - Y.chiOn C (-Δ) := by
  rw [deg_eq_interOn, interOn_eq_multiDiff]
  refine (congrFun (multiDiff_cons Δ ![] (Y.chiOn C)) 0).trans ?_
  rw [multiDiff_of_isEmpty, bwdDiff_apply, zero_sub]
end GlobalTheory.ProjVar.Var
