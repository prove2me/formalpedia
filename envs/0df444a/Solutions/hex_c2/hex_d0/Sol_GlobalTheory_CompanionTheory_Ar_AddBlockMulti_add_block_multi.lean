-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlockMulti.add_block_multi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:49:12.54418+00:00
-- url     : https://prove2.me/submissions/2db11190-5a8d-4441-981d-667e510cdbcb

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_37.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocks
import Theorems.hex_4b.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_coordTie_comp_equiv
import Theorems.hex_c3.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_coordTie_join

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlockMulti
open GlobalTheory.CompanionTheory.Ar.ProjCoord
namespace GlobalTheory.CompanionTheory.Ar.AddBlockMulti
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type)
    [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (K' : Type) [Fintype K']
    (J' : K' → Type) [∀ k, Fintype (J' k)] (s : (Σ k, J' k) → Ω),
    CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) →
    (∀ (k : K') (p : Cpt ξ), ∃ i, InChart ξ (fun i' : J' k => s ⟨k, i'⟩) i p) →
    CoordTie ℤ ξ fun c' : (k : K ⊕ K') → Sum.elim J J' k =>
      (∏ k, y ⟨k, c' (Sum.inl k)⟩) * ∏ k, s ⟨k, c' (Sum.inr k)⟩ := by
  intro X Ω _ ξ K _ J _ y K' _ J' _ s h hs
  have hw : ∀ p : Cpt ξ, ∃ i, InChart ξ (fun c : (k : K') → J' k => ∏ k, s ⟨k, c k⟩) i p := by
    intro p
    choose i hi using fun k => hs k p
    refine ⟨i, Finset.prod_ne_zero_iff.2 fun k _ => (hi k).1, fun c' => ?_⟩
    rw [← Finset.prod_div_distrib]
    exact prod_mem fun k _ => (hi k).2 (c' k)
  have h2 := coordTie_join (κ := (k : K) → J k) (κ' := (k : K') → J' k) h hw
  exact coordTie_comp_equiv (Equiv.sumPiEquivProdPi (Sum.elim J J')) h2
end GlobalTheory.CompanionTheory.Ar.AddBlockMulti
