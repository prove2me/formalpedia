-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewWords.lap_comm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:33:24.49013+00:00
-- url     : https://prove2.me/submissions/f9e25947-37c7-4d3f-bb37-4c2d54a9afb8

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
import Theorems.hex_1e.hex_fb.Thm_GlobalTheory_CompanionTheory_SkewWords_bsum_nonneg
import Theorems.hex_78.hex_ee.Thm_GlobalTheory_CompanionTheory_SkewWords_bound_of_mem
import Theorems.hex_3c.hex_6e.Thm_GlobalTheory_CompanionTheory_SkewWords_lap_comm_mem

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
theorem _root_.solution (c : ι → ι → ι → ℝ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ k, (c i j k : ℂ) • X k) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List ι, w.length = m → ∀ u,
      ‖(lap X * wd X w - wd X w * lap X) u‖ ≤ C * bsum X (m + 1) u := by
  have h : ∀ v : List.Vector ι m, ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      ‖(lap X * wd X v.1 - wd X v.1 * lap X) u‖ ≤ C * bsum X (m + 1) u := fun v => by
    have := lap_comm_mem X c hc v.1
    rw [v.2] at this
    exact bound_of_mem X this
  choose C hC h using h
  refine ⟨∑ v, C v, sum_nonneg fun v _ => hC v, fun w hw u => ?_⟩
  refine (h ⟨w, hw⟩ u).trans (mul_le_mul_of_nonneg_right ?_ (bsum_nonneg X _ u))
  exact Finset.single_le_sum (f := C) (fun v _ => hC v) (mem_univ _)
end GlobalTheory.CompanionTheory.SkewWords
