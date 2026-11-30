-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwoLevelLat.tens_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:58:59.558124+00:00
-- url     : https://prove2.me/submissions/35659b74-9387-4786-a997-14b7ec797c9e

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
import Definitions.hex_16.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFlagCmTypeDegree
import Theorems.hex_9e.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_TwoLevelLat_tens_one_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Num.HodgeModel
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwoLevelLat
noncomputable section
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.TwoLevelLat
theorem _root_.solution (Λ : Lat ξ Ω) (q : Cpt ξ) {g : Ω} (hg : g ≠ 0)
    (h : Lat.tens (fun _ : Unit => Λ) (fun _ => (1 : ℤ)) q = Submodule.span (regAt ξ q) {g}) :
    Λ q = Submodule.span (regAt ξ q) {g} := by
  rw [← h]
  refine le_antisymm ?_ (tens_one_le Λ q)
  by_cases hex : ∃ t, Λ.IsGenAt q t
  · obtain ⟨t, ht⟩ := hex
    rw [ht.2, Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ?_
    exact ⟨fun _ => t, fun _ => ht, by simp⟩
  · exfalso
    have hle : Lat.tens (fun _ : Unit => Λ) (fun _ => (1 : ℤ)) q ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro t ⟨s, hs, rfl⟩
      exact absurd ⟨s (), hs ()⟩ hex
    have hmem : g ∈ Lat.tens (fun _ : Unit => Λ) (fun _ => (1 : ℤ)) q := by
      rw [h]; exact Submodule.mem_span_singleton_self g
    exact hg ((Submodule.mem_bot _).mp (hle hmem))
end GlobalTheory.CompanionTheory.Ar.TwoLevelLat
