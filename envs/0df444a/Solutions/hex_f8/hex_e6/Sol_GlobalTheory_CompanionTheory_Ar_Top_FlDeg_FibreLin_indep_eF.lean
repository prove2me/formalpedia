-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_eF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:02.24782+00:00
-- url     : https://prove2.me/submissions/bb3bbfb8-bb00-4635-a786-8060caf2c58a

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
variable {Ψ N K}
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution : AlgebraicIndependent ℚ (eF Ψ N K) := by
  have hx : AlgebraicIndependent ℚ (fun v : Ψ × Fin N × Fin N => algebraMap (GRing Ψ N) (ΩFl Ψ N) (X v)) :=
    (algebraicIndependent_X _ ℚ).map' (f := (algebraMap (GRing Ψ N) (ΩFl Ψ N)).toRatAlgHom)
      (IsFractionRing.injective _ _)
  have hy : AlgebraicIndependent (ΩFl Ψ N) (tF Ψ N : K → CF Ψ N K) :=
    (algebraicIndependent_X _ (ΩFl Ψ N)).map'
      (f := IsScalarTower.toAlgHom (ΩFl Ψ N) (MvPolynomial K (ΩFl Ψ N)) (CF Ψ N K))
      (IsFractionRing.injective _ _)
  haveI : @IsScalarTower ℚ (ΩFl Ψ N) (CF Ψ N K) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact hx.sumElim_comp hy
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
