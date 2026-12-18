-- Prove2me | solution 2 for GlobalTheory.ThetaRegularizationComparison.tmul_cancel_right
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:04:40.006676+00:00
-- url     : https://prove2.me/submissions/7561c903-c61a-4689-aa7b-479e7834910d

import Mathlib
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSmul
import Definitions.hex_50.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFramesDoublingPolynomialExistsStatement
import Definitions.hex_90.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopGridStagePolynomialExists
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTowerStageFiniteFactorStatement
import Definitions.hex_70.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatchedFlipThetaIntegral
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialRouteSubmodule
import Definitions.hex_17.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalMatchingOfHoweDualityStatement
import Definitions.hex_56.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralsOfMinguezStatement
import Definitions.hex_9d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageFactorNonvanishingScalars
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.ConstRatio (Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaRegularizationComparison
theorem _root_.solution {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] {y : Q} (hy : y ≠ 0) {u u' : P}
    (h : u ⊗ₜ[ℂ] y = u' ⊗ₜ[ℂ] y) : u = u' := by
  let b := Module.Basis.ofVectorSpace ℂ Q
  have hne : b.repr y ≠ 0 := fun h0 => hy (b.repr.injective (by simpa using h0))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  let g : Q →ₗ[ℂ] ℂ := (b.repr y i)⁻¹ • b.coord i
  have hg : g y = 1 := by simp [g, inv_mul_cancel₀ hi]
  have h1 := congrArg (fun t => TensorProduct.rid ℂ P (TensorProduct.map LinearMap.id g t)) h
  simpa [hg] using h1
