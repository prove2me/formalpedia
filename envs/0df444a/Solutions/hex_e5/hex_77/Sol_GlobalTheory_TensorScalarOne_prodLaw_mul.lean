-- Prove2me | solution 1 for GlobalTheory.TensorScalarOne.prodLaw_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:39:24.102493+00:00
-- url     : https://prove2.me/submissions/0d2b3d41-37aa-470a-9727-8d6a9a3b7093

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_5d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepOrthogonalSumEqUnitSmulProductStatement
import Definitions.hex_f7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionalInvarianceProductStatement
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_52.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilTensorRuleScalarEqOne
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.TensorScalarOne
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S A B T : HSp D} {o : OrthDec S A B} {omS : Om S T} {omA : Om A T}
    {omB : Om B T} {χA χB χT : (AE D)ˣ →* Circle}
namespace GlobalTheory.TensorScalarOne
theorem _root_.solution (hA : IsWeilDatumO ψ A T χA χT omA) (hB : IsWeilDatumO ψ B T χB χT omB)
    {a a' : GA D A} {b b' : GA D B} {h h' : GA D T} {c c' : ℂ}
    (h1 : ProdLaw ψ o omS omA omB a b h c) (h2 : ProdLaw ψ o omS omA omB a' b' h' c') :
    ProdLaw ψ o omS omA omB (a * a') (b * b') (h * h') (c * c') := by
  intro fA fB hfA hfB
  have eS : ((o.emb (a * a', b * b'), h * h') : GA D S × GA D T) = (o.emb (a, b), h) * (o.emb (a', b'), h') := by
    rw [Prod.mk_mul_mk, ← map_mul, Prod.mk_mul_mk]
  have eA : ((a * a', h * h') : GA D A × GA D T) = (a, h) * (a', h') := rfl
  have eB : ((b * b', h * h') : GA D B × GA D T) = (b, h) * (b', h') := rfl
  rw [eS, eA, eB, map_mul omS, map_mul omA, map_mul omB, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, h2 fA fB hfA hfB, LinearMap.map_smul, h1 _ _ (hA.om_pres _ fA hfA) (hB.om_pres _ fB hfB),
    smul_smul, mul_comm c' c]
end GlobalTheory.TensorScalarOne
