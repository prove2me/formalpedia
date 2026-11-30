-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.zOp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:39.518484+00:00
-- url     : https://prove2.me/submissions/497f2943-8699-4d85-81cf-5c0087ea975d

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_08.hex_fc.Thm_GlobalTheory_CompanionTheory_WaveMult_Swap_gel_zero
import Theorems.hex_f4.hex_4c.Thm_GlobalTheory_CompanionTheory_WaveMult_gel_agree_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveZ
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveZ
theorem _root_.solution (hR : RCalc) (w : List (Bool × ℕ)) : Set.EqOn (zOp w (0 : Mat n → V)) 0 (GLs n) := by
  induction w with
  | nil =>
    intro x _
    rfl
  | cons p w ih =>
    obtain ⟨s, m⟩ := p
    intro x hx
    show PositivityTheory.RgBcC.gel s m (PositivityTheory.RgBcC.zOp w (0 : PositivityTheory.RgTw.Mat n → V)) x = 0
    rw [GlobalTheory.CompanionTheory.WaveMult.gel_agree_GLs s m ih x hx]
    exact GlobalTheory.CompanionTheory.WaveMult.Swap.gel_zero hR s m hx
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
