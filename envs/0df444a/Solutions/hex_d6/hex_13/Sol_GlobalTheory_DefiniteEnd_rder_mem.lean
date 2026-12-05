-- Prove2me | solution 1 for GlobalTheory.DefiniteEnd.rder_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:48:05.720847+00:00
-- url     : https://prove2.me/submissions/4fe85fa3-8eb8-4018-8b6e-933dc8276cac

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
import Theorems.hex_f1.hex_98.Thm_GlobalTheory_DefiniteEnd_coefFun_mul
import Theorems.hex_2b.hex_77.Thm_GlobalTheory_DefiniteEnd_exists_deriv
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem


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
variable {c}
variable {F : GA D V → c.W}
namespace GlobalTheory.DefiniteEnd
theorem _root_.solution (hθ : IsInfFam θ) (hc : c.Is) (hF : ∀ g, ∀ k ∈ GinfC V, F (g * k) = F g) {τ : D.what₂.Tau}
    {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) {φ : GA D V → ℂ}
    (hφ : φ ∈ LinearMap.range (coefFun c F)) : Rder θ V τ X φ ∈ LinearMap.range (coefFun c F) := by
  obtain ⟨ℓ, rfl⟩ := hφ
  obtain ⟨h0, A, hA⟩ := exists_deriv hθ hc hX
  refine ⟨ℓ.comp A, funext fun g => ?_⟩
  have e : (fun t : ℝ => coefFun c F ℓ (g * oneP θ V τ X t)) =
      fun t => ℓ (invOp c (oneP θ V τ X t) (invOp c g (F g))) :=
    funext fun t => coefFun_mul c hF ℓ g (GlobalTheory.PointAtPlaceHom.atTau_mem V τ _)
  have h1 := ((ℓ.comp (ContinuousLinearMap.apply ℂ c.W (invOp c g (F g)))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hA 0)
  rw [h0] at h1
  rw [Rder, e]
  exact h1.deriv.symm
end GlobalTheory.DefiniteEnd
