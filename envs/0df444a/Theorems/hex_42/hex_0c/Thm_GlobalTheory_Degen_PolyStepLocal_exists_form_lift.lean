-- Prove2me | Theorems.hex_42.hex_0c.Thm_GlobalTheory_Degen_PolyStepLocal_exists_form_lift
-- name    : GlobalTheory.Degen.PolyStepLocal.exists_form_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:09.783281+00:00
-- url     : https://prove2.me/theorems/420c5774-712e-5658-9c40-2c4eaa445418
-- title:
--   Poly Step Local: exists form lift
-- statement:
--   The Poly Step Local construction uses the exists form lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFormCorrectionNextThickeningLocal.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFormCorrectionNextThickeningLocal.lean#L44-L53

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmpleStatement
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_3e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubmoduleEqTopOfSupSmulOfIsNilpotent
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_38.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsVeryAmpleH1Zero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFormCorrectionOfVanishingAfterBaseChangeStatement
import Definitions.hex_94.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFormCorrectionNextThickeningLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Degen GlobalTheory.Degen.PolyStepLocal

theorem GlobalTheory.Degen.PolyStepLocal.exists_form_lift {σ R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (hg : Function.Surjective g)
    {F : MvPolynomial σ R'} {t : ℕ} (hF : F.IsHomogeneous t) :
    ∃ G : MvPolynomial σ R, G.IsHomogeneous t ∧ MvPolynomial.map g G = F := by sorry
