-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.pS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:04.49956+00:00
-- url     : https://prove2.me/submissions/39e75fcf-3a89-4c94-b04c-85e74a6c9155

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ} (hNM : N ≤ M)
    (f : SchwartzMap E ℂ) : pS N f ≤ pS M f := by
  have hs : Finset.range (N + 1) ⊆ Finset.range (M + 1) :=
    Finset.range_subset_range.2 (by omega)
  unfold pS
  calc ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j f
      ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (M + 1), SchwartzMap.seminorm ℝ i j f :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hs
          fun _ _ _ => apply_nonneg _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
          fun _ _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _
end GlobalTheory.CompanionTheory.PrimalIntC
