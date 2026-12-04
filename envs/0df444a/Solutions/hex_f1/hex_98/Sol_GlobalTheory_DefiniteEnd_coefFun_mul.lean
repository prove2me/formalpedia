-- Prove2me | solution 1 for GlobalTheory.DefiniteEnd.coefFun_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:15.687013+00:00
-- url     : https://prove2.me/submissions/965a8431-edfe-469c-b8de-292d66f41dc3

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Theorems.hex_1b.hex_00.Thm_GlobalTheory_DefiniteEnd_invOp_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
open NumberField Matrix
open scoped TensorProduct ContDiff Topology ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteEnd
variable {D : D7}
variable {V : HSp D} (c : CoefA V) {θ : InfFam D}
namespace GlobalTheory.DefiniteEnd
theorem _root_.solution {F : GA D V → c.W} (hF : ∀ g, ∀ k ∈ GinfC V, F (g * k) = F g) (ℓ : c.W →L[ℂ] ℂ) (g : GA D V)
    {k : GA D V} (hk : k ∈ GinfC V) : coefFun c F ℓ (g * k) = ℓ (invOp c k (invOp c g (F g))) := by
  show ℓ (invOp c (g * k) (F (g * k))) = _
  rw [hF g k hk, invOp_mul]; rfl
end GlobalTheory.DefiniteEnd
