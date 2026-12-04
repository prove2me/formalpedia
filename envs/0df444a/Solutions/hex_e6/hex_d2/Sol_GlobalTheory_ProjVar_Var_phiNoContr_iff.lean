-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.phiNoContr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:42:56.743608+00:00
-- url     : https://prove2.me/submissions/87dd1186-7d63-4df2-a9c2-fbc287776236

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_c6.hex_37.Thm_GlobalTheory_ProjVar_Var_ratSet_linSys
import Theorems.hex_a9.hex_27.Thm_GlobalTheory_Cartier_Presents_noContract_iff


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
variable {Δ : Y.Dv} {n : ℕ} (b : Fin n → Y.H0 Δ)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (h : (Y.linSys b).BasePointFree) (bd : Y.Cl) :
    Y.phiNoContr Δ (Set.range fun j => (b j : Y.Fn)) bd ↔ (Y.linSys b).NoContract bd :=
  Y.ratSet_linSys b ▸ Presents.noContract_iff (S := Y.linSys b) (presents_toLB Δ) h bd
end GlobalTheory.ProjVar.Var
