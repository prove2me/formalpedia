-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.mem_riemannRoch_iff_effective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:39:58.286746+00:00
-- url     : https://prove2.me/submissions/63e1b077-43e1-492c-9105-ce98cc6bdd04

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_ae.hex_5b.Thm_GlobalTheory_Cartier_CartierDiv_mem_sections_iff_eff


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {Δ : Y.Dv} {g : Y.Fnˣ} :
    (g : Y.Fn) ∈ Y.H0 Δ ↔ Y.Eff (principal g + Δ) := mem_sections_iff_eff
end GlobalTheory.ProjVar.Var
