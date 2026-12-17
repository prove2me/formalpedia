-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceTestFunction.isUnit_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:38.246534+00:00
-- url     : https://prove2.me/submissions/0d5d73dd-f67b-4c60-a456-0328a7ecd76d

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_df.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartIntegralStatement
import Definitions.hex_a8.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PointHTOfFargues
import Definitions.hex_ec.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointsDefinedGenericStatement
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_50.hex_18.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPar
import Definitions.hex_8e.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLat
import Definitions.hex_79.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPol
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_fe.hex_55.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceTestFunction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceTestFunction
open GlobalTheory.CompanionTheory.Ar.HT
namespace PositivityTheory.Xgn.SequenceTestFunction
theorem _root_.solution {C O : Type} [Field C] [CommRing O] [Algebra O C] {v : Valuation C NNReal}
    (hv : v.Integers O) {p a : ℕ} (hp : v (algebraMap O C (p : O)) < 1) (h : a.Coprime p) : IsUnit (a : O) := by
  rw [hv.isUnit_iff_valuation_eq_one]
  by_contra hne
  have h1 : v (algebraMap O C (a : O)) < 1 := lt_of_le_of_ne (hv.map_le_one _) hne
  obtain ⟨r, s, hrs⟩ := Nat.Coprime.cast (R := O) h
  have h2 : v (algebraMap O C (r * a + s * p)) < 1 := by
    rw [map_add, map_mul, map_mul]
    refine Valuation.map_add_lt v ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_right (hv.map_le_one _) zero_le h1
    · exact mul_lt_one_of_nonneg_of_lt_one_right (hv.map_le_one _) zero_le hp
  rw [hrs, map_one, map_one] at h2
  exact lt_irrefl _ h2
end PositivityTheory.Xgn.SequenceTestFunction
