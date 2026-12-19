-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.exists_common_finiteCompression
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:13.93376+00:00
-- url     : https://prove2.me/submissions/4393a4c7-19aa-4bf4-9805-161bf181fd45

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_0d.hex_e4.Thm_CVQKD_TraceClass_HermitianTC_exists_finiteIsometry_containing

noncomputable section

/-! Common finite compressions in the genuine trace norm. Limits are taken
at already-existing operators; no completeness of HermitianTC is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem solution (T : J → HermitianTC E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E), ∀ j,
      ‖T j - sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (T j))‖ < ε := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  choose A B hA hB hT using fun j => positive_decomposition (T j)
  choose s hs using fun j => exists_columnApprox b (hA j) (by linarith : 0 < ε / 4)
  choose t ht using fun j => exists_columnApprox b (hB j) (by linarith : 0 < ε / 4)
  let v := fun j i => CFC.sqrt (operator (A j)) (b i)
  let w := fun j i => CFC.sqrt (operator (B j)) (b i)
  let vectors : Finset E := Finset.univ.biUnion (fun j => (s j).image (v j) ∪ (t j).image (w j))
  obtain ⟨m, U, hU⟩ := exists_finiteIsometry_containing vectors
  have hv (j : J) (i : ι) (hi : i ∈ s j) : ∃ y, U y = v j i := by
    apply hU
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
  have hw (j : J) (i : ι) (hi : i ∈ t j) : ∃ y, U y = w j i := by
    apply hU
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
  have hfixRank (x : E) (hx : ∃ y, U y = x) :
      sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (rankOneHermitian x)) = rankOneHermitian x := by
    obtain ⟨y, rfl⟩ := hx
    have hr := sandwichMap_rankOneHermitian U.toContinuousLinearMap y
    change sandwichMap U.toContinuousLinearMap (rankOneHermitian y) = rankOneHermitian (U y) at hr
    rw [← hr, sandwichMap_adjoint_isometry]
  let R := fun j => columnApprox b (A j) (s j) - columnApprox b (B j) (t j)
  have hfix (j : J) : sandwichMap U.toContinuousLinearMap
      (sandwichMap U.toContinuousLinearMap.adjoint (R j)) = R j := by
    dsimp [R, columnApprox]
    simp only [map_sub, map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      exact hfixRank (v j i) (hv j i hi)
    · apply Finset.sum_congr rfl
      intro i hi
      exact hfixRank (w j i) (hw j i hi)
  have happrox (j : J) : ‖T j - R j‖ < ε / 2 := by
    rw [hT j]
    have he : A j - B j - R j =
        (A j - columnApprox b (A j) (s j)) - (B j - columnApprox b (B j) (t j)) := by
      dsimp [R]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans_lt (by linarith [hs j, ht j])
  have hcontract (Q : HermitianTC E) :
      ‖sandwichMap U.toContinuousLinearMap (sandwichMap U.toContinuousLinearMap.adjoint Q)‖ ≤ ‖Q‖ := by
    rw [sandwichMap_isometry_norm]
    exact sandwichMap_contraction _ (by simpa using isometry_norm_le U) Q
  refine ⟨m, U, ?_⟩
  intro j
  have he : T j - sandwichMap U.toContinuousLinearMap
      (sandwichMap U.toContinuousLinearMap.adjoint (T j)) =
      (T j - R j) - sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (T j - R j)) := by
    rw [map_sub, map_sub, hfix j]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans_lt (by
    have hc := hcontract (T j - R j)
    linarith [happrox j])
