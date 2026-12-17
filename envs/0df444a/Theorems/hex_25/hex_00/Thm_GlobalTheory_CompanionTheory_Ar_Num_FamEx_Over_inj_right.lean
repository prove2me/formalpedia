-- Prove2me | Theorems.hex_25.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_inj_right
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.inj_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:21:59.014586+00:00
-- url     : https://prove2.me/theorems/2500a575-71c1-510f-9242-b8e0ae425249
-- title:
--   Over: inj right
-- statement:
--   The Over construction uses the inj right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L379-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L379-L380

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
import Definitions.hex_82.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSubgroupBaseChangeStatement
import Definitions.hex_c6.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorsionInjectiveStatement
import Definitions.hex_81.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralPointsEqOfGenericStatement
import Definitions.hex_a7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeRelayStatement
import Definitions.hex_99.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChartStatement
import Definitions.hex_5e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeTotal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω] {K : Type} [Fintype K] {J : K → Type}
  (y : (Σ k, J k) → Ω) (s t : ∀ k, J k)
variable {y s t}

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.inj_right : Function.Injective (algebraMap (CR O y t) (ovl O y s t)) := by sorry
