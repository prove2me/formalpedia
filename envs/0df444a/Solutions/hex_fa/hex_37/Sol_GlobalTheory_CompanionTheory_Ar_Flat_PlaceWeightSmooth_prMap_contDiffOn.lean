-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.prMap_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:12.613961+00:00
-- url     : https://prove2.me/submissions/a076674c-1338-4a34-b67a-f87a8767ba20

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_e6.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_blockSq_pos
import Theorems.hex_e4.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_blockSq_contDiff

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
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
theorem _root_.solution {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (prMap (K := K) (ι := ι)) (nzBlocks K ι) := by
  rw [contDiffOn_pi]
  intro q
  have hq : (fun z : (Σ k, ι k) → ℂ => prMap z q) = fun z =>
      (blockSq z q.1)⁻¹ • (z ⟨q.1, q.2.1⟩ * (starRingEnd ℂ) (z ⟨q.1, q.2.2⟩)) := by
    funext z
    rw [Complex.real_smul, Complex.ofReal_inv, prMap, div_eq_inv_mul]
  rw [hq]
  have hs : ContDiff ℝ n fun z : (Σ k, ι k) → ℂ => (starRingEnd ℂ) (z ⟨q.1, q.2.2⟩) := by
    have h0 := Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ (n := n) (⟨q.1, q.2.2⟩ : Σ k, ι k))
    simpa [Function.comp_def] using h0
  have h1 : ContDiffOn ℝ n (fun z : (Σ k, ι k) → ℂ => (blockSq z q.1)⁻¹) (nzBlocks K ι) :=
    (blockSq_contDiff q.1).contDiffOn.inv fun z hz =>
      (blockSq_pos ((show ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0 from hz) q.1)).ne'
  have h2 : ContDiffOn ℝ n (fun z : (Σ k, ι k) → ℂ => z ⟨q.1, q.2.1⟩ * (starRingEnd ℂ) (z ⟨q.1, q.2.2⟩))
      (nzBlocks K ι) :=
    ((contDiff_apply ℝ ℂ (n := n) (⟨q.1, q.2.1⟩ : Σ k, ι k)).mul hs).contDiffOn
  exact ContDiffOn.smul h1 h2
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
