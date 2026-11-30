-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewWords.qsum_le_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:17:16.981056+00:00
-- url     : https://prove2.me/submissions/01d66ffc-e056-45fa-9f07-03e8d2a2dbb2

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)
namespace GlobalTheory.CompanionTheory.SkewWords
theorem _root_.solution (m : ℕ) (u : V) : qsum X m u ≤ qsum X (m + 1) u := by
  unfold qsum
  rw [sum_range_succ _ (m + 1)]
  exact le_add_of_nonneg_right (norm_nonneg _)
end GlobalTheory.CompanionTheory.SkewWords
