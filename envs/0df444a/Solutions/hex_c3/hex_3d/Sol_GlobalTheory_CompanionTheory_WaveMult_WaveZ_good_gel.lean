-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.good_gel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:32.270201+00:00
-- url     : https://prove2.me/submissions/2de01d79-aa43-45f9-a390-71781e4943ce

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_92.hex_e8.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_good_sum
import Theorems.hex_87.hex_46.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_good_Epow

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
theorem _root_.solution (s : Bool) (m : ℕ) : Good (V := V) (gel (n := n) s m) := by
  show GlobalTheory.CompanionTheory.WaveMult.WaveZ.Good (fun f : PositivityTheory.RgTw.Mat n → V =>
    ∑ a, PositivityTheory.RgBcC.Epow s m a a f)
  exact GlobalTheory.CompanionTheory.WaveMult.WaveZ.good_sum _ _ fun a => GlobalTheory.CompanionTheory.WaveMult.WaveZ.good_Epow s m a a
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
