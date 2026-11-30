-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.prMap_mem_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:49:30.279806+00:00
-- url     : https://prove2.me/submissions/8da63b67-818d-40a5-8036-3ac780475223

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_prMap_smul
import Theorems.hex_4a.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_exists_normalize
import Theorems.hex_3a.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_ptOver_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
open GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
theorem _root_.solution {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} {σ : F →+* ℂ} {z : (Σ k, ι k) → ℂ}
    (hz : PtOver y φ σ z) : prMap z ∈ prMap '' overSet y φ σ := by
  obtain ⟨c, hc, hu⟩ := exists_normalize hz.1.1
  exact ⟨_, ⟨hu, ptOver_smul hz c hc⟩, prMap_smul c z hc⟩
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
