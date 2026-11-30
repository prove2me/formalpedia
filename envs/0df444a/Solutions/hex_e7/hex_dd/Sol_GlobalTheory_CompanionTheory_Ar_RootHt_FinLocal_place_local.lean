-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.place_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:26.959145+00:00
-- url     : https://prove2.me/submissions/e2f53ab5-8b89-453a-b9af-b528a34e832d

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero
import Theorems.hex_c0.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_place_one
import Theorems.hex_c9.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_place_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
theorem _root_.solution (L : Type) [Field L] [NumberField L] (v : FinitePlace L) (A : Type) [CommRing A]
    [Algebra (𝓞 L) A] [IsLocalization.AtPrime A (FinitePlace.maximalIdeal v).asIdeal] [Algebra A L]
    [IsScalarTower (𝓞 L) A L] :
    (∀ r : A, v (algebraMap A L r) ≤ 1) ∧ ∀ r : A, v (algebraMap A L r) = 1 → IsUnit r := by
  have hs : ∀ r : A, ∃ (a s : 𝓞 L), s ∉ (FinitePlace.maximalIdeal v).asIdeal ∧
      r * algebraMap (𝓞 L) A s = algebraMap (𝓞 L) A a := fun r => by
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (FinitePlace.maximalIdeal v).asIdeal.primeCompl r
    exact ⟨a, s, s.2, e⟩
  have hv : ∀ (r : A) (a s : 𝓞 L), s ∉ (FinitePlace.maximalIdeal v).asIdeal →
      r * algebraMap (𝓞 L) A s = algebraMap (𝓞 L) A a → v (algebraMap A L r) = v (algebraMap (𝓞 L) L a) :=
    fun r a s hs' e => by
      have e1 := congrArg (fun t => v (algebraMap A L t)) e
      simp only [map_mul, ← IsScalarTower.algebraMap_apply, place_one L v s hs', _root_.mul_one] at e1
      exact e1
  refine ⟨fun r => ?_, fun r hr => ?_⟩
  · obtain ⟨a, s, h1, h2⟩ := hs r
    rw [hv r a s h1 h2]
    exact place_le L v a
  · obtain ⟨a, s, h1, h2⟩ := hs r
    rw [hv r a s h1 h2] at hr
    have ha : a ∉ (FinitePlace.maximalIdeal v).asIdeal := fun h => by
      have := (FinitePlace.norm_lt_one_iff_mem L (FinitePlace.maximalIdeal v) a).2 h
      rw [FinitePlace.norm_embedding_eq, hr] at this
      exact lt_irrefl _ this
    have hu : IsUnit (algebraMap (𝓞 L) A a) :=
      IsLocalization.map_units A (⟨a, ha⟩ : (FinitePlace.maximalIdeal v).asIdeal.primeCompl)
    rw [← h2] at hu
    exact isUnit_of_mul_isUnit_left hu
end GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
