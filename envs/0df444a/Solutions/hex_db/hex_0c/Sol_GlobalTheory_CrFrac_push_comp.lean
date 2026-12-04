-- Prove2me | solution 1 for GlobalTheory.CrFrac.push_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:04.719916+00:00
-- url     : https://prove2.me/submissions/06146fbb-2573-47bf-839c-7cb4dd4dcf52

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_6f.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineDeformationAmalgamateOverFibreProductStatement
import Definitions.hex_b8.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdIdealEqBotOfCrystallineDeformationStatement
import Definitions.hex_43.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementUnramifiedTwistEqPowMulUnitStatement
import Definitions.hex_0e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryIdealSaturatorsMapAlgHomStatement
import Definitions.hex_9b.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsTruncatedPolynomialThickeningFibreSquareStatement
import Definitions.hex_33.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineTwistByUnramifiedCharacterStatement
import Definitions.hex_f0.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineDeformationPointsSaturatedOrdinaryIde
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.CrFrac
namespace GlobalTheory.CrFrac
theorem _root_.solution {O R A B' Γ : Type} [CommRing O] [CommRing R] [CommRing A] [CommRing B'] [Algebra O R]
    [Algebra O A] [Algebra O B'] [Group Γ] (g : A →ₐ[O] B') (F : R →ₐ[O] A) (r : Γ →* GG 3 R) :
    push (g.comp F) r = (GG.map (g : A →+* B')).comp (push F r) := rfl
end GlobalTheory.CrFrac
