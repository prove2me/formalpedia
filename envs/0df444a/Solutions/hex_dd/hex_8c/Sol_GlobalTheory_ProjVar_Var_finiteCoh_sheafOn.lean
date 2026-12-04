-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.finiteCoh_sheafOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:33:01.84989+00:00
-- url     : https://prove2.me/submissions/d72e54eb-37fe-4612-88b3-1adbfcfa64cf

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_91.hex_45.Thm_GlobalTheory_FiniteCohTwists_pushforward_of_isClosedImmersion
import Theorems.hex_36.hex_68.Thm_GlobalTheory_IsAmpleLB_finiteCohTwists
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
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (Z : Y.Cl) (Δ : Y.Dv) : FiniteCoh F (Y.sheafOn Z Δ) := by
  letI := algebraΓAlong F (redι Z)
  have hf := algebraMap_eq_strHom F (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
  have : IsProper (strHom F (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) := by
    rw [← comp_strHom (appTop_algebraMap_along F (redι Z)), strHom_eq Y.algebraMap_Γ]
    infer_instance
  exact ((Y.isAmple_projective_O_one.pull_of_isClosedImmersion (redι Z)).finiteCohTwists hf
    (structureModule _)).pushforward_of_isClosedImmersion (appTop_algebraMap_along F (redι Z)) _
      (isLB_toLB Δ)
end GlobalTheory.ProjVar.Var
