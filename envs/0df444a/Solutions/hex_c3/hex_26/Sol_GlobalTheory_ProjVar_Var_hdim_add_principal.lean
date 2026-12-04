-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.hdim_add_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:07:31.480603+00:00
-- url     : https://prove2.me/submissions/afbfca2d-8c86-4d43-a06f-ff93b91fbf3d

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_f3.hex_14.Thm_GlobalTheory_ProjVar_Var_hdim_congr
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_Cartier_toPic_principal
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_hdim_congr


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
theorem _root_.solution (i : ℕ) (Δ : Y.Dv) (g : Y.Fnˣ) :
    Y.hdim i (Δ + principal g) = Y.hdim i Δ :=
  hdim_congr (by rw [map_add, toPic_principal, add_zero]) i
end GlobalTheory.ProjVar.Var
