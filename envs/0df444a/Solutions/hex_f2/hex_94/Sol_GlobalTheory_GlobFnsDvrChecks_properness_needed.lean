-- Prove2me | solution 1 for GlobalTheory.GlobFnsDvrChecks.properness_needed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:27:55.736484+00:00
-- url     : https://prove2.me/submissions/af0bd4bc-238a-4504-8808-06d5d5fd97ca

import Mathlib
import Definitions.hex_80.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobFnsDvrPf
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_55.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsUnimodularSolTwoTorsion
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_50.hex_c4.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotSurjectiveSplitTorus
import Theorems.hex_27.hex_9c.Thm_GlobalTheory_GlobFnsDvrChecks_not_surjective_splitTorus
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c9.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GlobalFunctionsDvrPowers_bijective_of_iso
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GlobFnsDvrChecks
namespace GlobalTheory.GlobFnsDvrChecks
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V]
    [IsDomain V] : ∃ t : SAB H (Sp V), ¬ Function.Bijective (powObj t.G 1).hom.appTop.hom := by
  refine ⟨GlobalTheory.Models.Inhab.trivTriple H (splitTorus (Sp V) (𝓞 E)) (GlobalTheory.Diag.isSemiAbelian _ _)
    (GlobalTheory.Diag.diagAct _ _ _), fun h => ?_⟩
  exact not_surjective_splitTorus (Sp V) (𝓞 E)
    (GlobalFunctionsDvrPowers.bijective_of_iso (ρ_ (splitTorus (Sp V) (𝓞 E))).symm h).2
end GlobalTheory.GlobFnsDvrChecks
