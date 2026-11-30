-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.good_Rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:51:40.111286+00:00
-- url     : https://prove2.me/submissions/14b68900-fd2c-48bb-b7d6-423159f9599e

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_5d.hex_e3.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_dt_Rd
import Theorems.hex_37.hex_34.Thm_GlobalTheory_CompanionTheory_WaveMult_Rd_agree_GLs
import Theorems.hex_39.hex_a0.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_pres_Rd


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
theorem _root_.solution (X : Mat n) : Good (V := V) (Rd X) := by
  exact ⟨GlobalTheory.CompanionTheory.WaveMult.ZJoint.pres_Rd X,
    fun F F' h x hx => GlobalTheory.CompanionTheory.WaveMult.Rd_agree_GLs X h x hx,
    fun U hU t g hg => GlobalTheory.CompanionTheory.WaveMult.WaveZ.dt_Rd X hU t hg⟩
end GlobalTheory.CompanionTheory.WaveMult.WaveZ
