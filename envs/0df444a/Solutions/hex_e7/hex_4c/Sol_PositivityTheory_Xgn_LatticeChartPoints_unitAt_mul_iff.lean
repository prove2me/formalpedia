-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeChartPoints.unitAt_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:25:39.208838+00:00
-- url     : https://prove2.me/submissions/4baf4e19-5e36-4ef2-96c8-2967d8ce27ee

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_a8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembership
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_1c.hex_0f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeChartPoints
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeChartPoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type}
namespace PositivityTheory.Xgn.LatticeChartPoints
theorem _root_.solution {q : Cpt ξ} {a s : Ω} (ha : unitAt ξ q a) : unitAt ξ q (a * s) ↔ unitAt ξ q s := by
  obtain ⟨h0, h1, h2⟩ := ha
  constructor
  · rintro ⟨k0, k1, k2⟩
    have hs : s ≠ 0 := right_ne_zero_of_mul k0
    refine ⟨hs, ?_, ?_⟩
    · have : s = a⁻¹ * (a * s) := by field_simp
      rw [this]; exact mul_mem h2 k1
    · have : s⁻¹ = a * (a * s)⁻¹ := by field_simp
      rw [this]; exact mul_mem h1 k2
  · rintro ⟨k0, k1, k2⟩
    refine ⟨mul_ne_zero h0 k0, mul_mem h1 k1, ?_⟩
    rw [mul_inv]; exact mul_mem h2 k2
end PositivityTheory.Xgn.LatticeChartPoints
