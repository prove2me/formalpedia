-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Num.coe_labelInt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:22.74467+00:00
-- url     : https://prove2.me/submissions/92b9a0ef-c357-4911-a435-46d7a905e41c

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_f9.hex_29.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AbelianFrobeniusLiftStatement
import Definitions.hex_8d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FrobeniusShapeOfSidePreservingStatement
import Definitions.hex_d4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusLabelsShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {l : Level H}
theorem solution (c : Coeff l) (s : CMType H ⊕ CMType H) (a : 𝓞 E) :
    ((labelInt c s a : 𝓞 c.F) : c.F) = labelEmb c s a := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold c.F; try unfold labelEmb; first | rfl | simp_all | ring | omega | grind | aesop)
