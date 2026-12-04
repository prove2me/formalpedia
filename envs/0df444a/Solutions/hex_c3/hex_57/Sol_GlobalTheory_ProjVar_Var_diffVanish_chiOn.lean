-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.diffVanish_chiOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:05:31.533501+00:00
-- url     : https://prove2.me/submissions/74908b03-f09e-4380-8f33-1066d1657194

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_70.hex_01.Thm_GlobalTheory_DiffVanish_chiPic_pushforward_of_isAffineHom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_60.hex_1d.Thm_GlobalTheory_IsAmpleLB_diffVanish_chiPic_of_isProper
import Theorems.hex_a1.hex_48.Thm_GlobalTheory_IsAmpleLB_pull_of_isClosedImmersion
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_IsNef_pull_of_isClosedImmersion
import Theorems.hex_47.hex_2f.Thm_GlobalTheory_appTop_algebraMap_along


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
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {Z : Y.Cl} {d : ℕ} (hd : topologicalKrullDim (Z : Set Y.X) ≤ d) :
    DiffVanish (d + 1) (Y.chiOn Z) := by
  letI := algebraΓAlong F (redι Z)
  have hf := algebraMap_eq_strHom F (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
  have : IsProper (strHom F (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) := by
    rw [← comp_strHom (appTop_algebraMap_along F (redι Z)), strHom_eq Y.algebraMap_Γ]
    infer_instance
  exact (((Y.isAmple_projective_O_one.pull_of_isClosedImmersion (redι Z)).diffVanish_chiPic_of_isProper hf
    (structureModule _) (by rwa [suppDim_structureModule, topologicalKrullDim_red])
      ).chiPic_pushforward_of_isAffineHom (appTop_algebraMap_along F (redι Z))).comap toPic
end GlobalTheory.ProjVar.Var
