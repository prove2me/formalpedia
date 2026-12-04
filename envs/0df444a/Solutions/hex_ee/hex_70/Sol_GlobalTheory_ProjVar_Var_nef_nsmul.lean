-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.nef.nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:06:59.002077+00:00
-- url     : https://prove2.me/submissions/097dcb5b-01af-4320-ad29-8b077a25defc

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_45.hex_fb.Thm_GlobalTheory_ProjVar_Var_IsCurve_deg_nsmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {Y}
variable {Δ A B : Y.Dv} {L : LB Y.X}
namespace GlobalTheory.ProjVar.Var
namespace nef
theorem _root_.solution (h : Y.nef Δ) (n : ℕ) : Y.nef (n • Δ) := nef_iff.2 fun C hC =>
  (mul_nonneg (Nat.cast_nonneg n) (nef_iff.1 h C hC)).trans_eq (hC.deg_nsmul n Δ).symm
end nef
end GlobalTheory.ProjVar.Var
