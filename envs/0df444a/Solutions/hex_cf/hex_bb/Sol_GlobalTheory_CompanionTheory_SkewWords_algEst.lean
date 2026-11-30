-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewWords.algEst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:05:25.505194+00:00
-- url     : https://prove2.me/submissions/dcb373e2-113f-4d8a-9c9f-3aba2a0d7acd

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
import Theorems.hex_59.hex_22.Thm_GlobalTheory_CompanionTheory_SkewWords_norm_le_bsum
import Theorems.hex_8b.hex_33.Thm_GlobalTheory_CompanionTheory_SkewWords_bound_all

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
theorem _root_.solution : PositivityTheory.RgBcC.AlgEst := by
  intro V ι _ _ _ X c hs hc w
  obtain ⟨C, hC, h⟩ := bound_all X hs c hc w.length
  refine ⟨C, fun u => (norm_le_bsum X w rfl u).trans ((h u).trans (le_of_eq ?_))⟩
  rfl
end GlobalTheory.CompanionTheory.SkewWords
