-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.exists_fractionField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:46.248449+00:00
-- url     : https://prove2.me/submissions/f4143778-10bf-4b75-a918-72c458121f71

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {V : Type} (K : Type) {Ω : Type} (R : Type) [CommRing V] [IsDomain V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra K Ω] [Algebra V Ω] [IsScalarTower V K Ω] [CommRing R] [IsDomain R] [Algebra V R]
    [Algebra R Ω] [IsScalarTower V R Ω] [FaithfulSMul V R] [FaithfulSMul R Ω] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra R F) (_ : IsFractionRing R F) (_ : Algebra F Ω)
      (_ : Algebra K F), IsScalarTower R F Ω ∧ IsScalarTower K F Ω := by
  let F := FractionRing R
  let _ : Algebra F Ω := FractionRing.liftAlgebra R Ω
  have : IsScalarTower R F Ω := FractionRing.isScalarTower_liftAlgebra R Ω
  have hinj : Function.Injective ((algebraMap R F).comp (algebraMap V R)) :=
    (IsFractionRing.injective R F).comp (FaithfulSMul.algebraMap_injective V R)
  let _ : Algebra K F := (IsFractionRing.lift hinj).toAlgebra
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, this, ?_⟩
  refine .of_algebraMap_eq' (IsFractionRing.ringHom_ext (A := V) fun v => ?_)
  have e : algebraMap K F (algebraMap V K v) = algebraMap R F (algebraMap V R v) :=
    IsFractionRing.lift_algebraMap hinj v
  rw [RingHom.comp_apply, e, ← IsScalarTower.algebraMap_apply R F Ω,
    ← IsScalarTower.algebraMap_apply V K Ω, ← IsScalarTower.algebraMap_apply V R Ω]
end GlobalTheory.SS.MaxUnr
