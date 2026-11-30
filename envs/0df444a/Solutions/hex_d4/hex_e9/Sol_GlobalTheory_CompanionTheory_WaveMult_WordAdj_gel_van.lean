-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WordAdj.gel_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:13:55.830456+00:00
-- url     : https://prove2.me/submissions/7bf2051a-aa20-4ba5-ac60-51d63cbd2082

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_b8.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorCenterExpansionStatement
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_7f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjGelfValOfIsHerm
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDoubleSum
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_85.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorPairingAdjoint
import Theorems.hex_62.hex_5f.Thm_GlobalTheory_CompanionTheory_WaveMult_WordAdj_Epow_van
import Theorems.hex_f1.hex_3a.Thm_GlobalTheory_CompanionTheory_WaveK_Sym_cpt_inner_left
import Theorems.hex_b0.hex_14.Thm_GlobalTheory_CompanionTheory_WaveK_Sym_integrable_inner
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_CompanionTheory_WaveSpd_val_mem_GLs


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WordAdj
open GlobalTheory.CompanionTheory.WaveK.Sym (integrable_inner cpt_inner_left)
open GlobalTheory.CompanionTheory.WaveSpd (val_mem_GLs)
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.WordAdj
theorem _root_.solution (hL : LgFacts) {u : Mat n → V} {R : ℝ} (hu : ∀ y ∈ GLs n, R < lg y → u y = 0)
    (s : Bool) (m : ℕ) : ∀ y ∈ GLs n, R < lg y → gel s m u y = 0 := by
  intro y hy hR
  unfold gel
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun a _ => Epow_van hL hu s m a a y hy hR
end GlobalTheory.CompanionTheory.WaveMult.WordAdj
