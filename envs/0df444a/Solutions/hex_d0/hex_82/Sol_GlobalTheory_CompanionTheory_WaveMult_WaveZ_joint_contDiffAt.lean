-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.joint_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:42.25543+00:00
-- url     : https://prove2.me/submissions/bd52f497-8029-4ca9-8b73-f59d5e84a9a9

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_7d.hex_b4.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_isOpen_dom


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
theorem _root_.solution {U : ℝ → Mat n → V}
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Set.univ ×ˢ GLs n)) (t : ℝ) {g : Mat n} (hg : g ∈ GLs n) :
    ContDiffAt ℝ ∞ (Function.uncurry U) (t, g) := by
  exact hU.contDiffAt ((GlobalTheory.CompanionTheory.WaveMult.ZJoint.isOpen_dom n).mem_nhds ⟨Set.mem_univ t, hg⟩)
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
