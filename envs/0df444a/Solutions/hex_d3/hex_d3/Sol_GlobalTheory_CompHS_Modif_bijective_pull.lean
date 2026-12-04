-- Prove2me | solution 1 for GlobalTheory.CompHS.Modif.bijective_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:24:25.22773+00:00
-- url     : https://prove2.me/submissions/524c6090-1a87-4e83-9553-b95c99515a05

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_56.hex_b7.Thm_GlobalTheory_CompHS_isoOver_of_isIso
import Theorems.hex_34.hex_f7.Thm_GlobalTheory_CompHS_IsoOver_bijective_pull
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
open GlobalTheory.CompHS.Modif
variable {p : Y ⟶ Sp k} {U : Y.Opens} {D : ℕ}
variable (M : Modif p U D)
namespace GlobalTheory.CompHS.Modif
theorem _root_.solution {B : LB Y} (hB : B.IsLB) :
    Function.Bijective (H0.pull (p := p) (B := B) M.σ (le_refl M.opn)) := by
  have := M.iso
  exact (isoOver_of_isIso M.σ).bijective_pull hB (le_refl _) (le_refl _)
end GlobalTheory.CompHS.Modif
