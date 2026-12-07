-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.GelP.act_congr_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:59:08.531936+00:00
-- url     : https://prove2.me/submissions/4208ff99-529e-4fd6-b3d5-341c03c6d503

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Theorems.hex_b6.hex_1d.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_val_mem_GLs
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_CompanionTheory_RCalc_mul_mem_GLs
import Theorems.hex_d7.hex_01.Thm_GlobalTheory_CompanionTheory_WaveAll_mul_mem_GLs
import Theorems.hex_82.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveKer_mul_mem_GLs
import Theorems.hex_a0.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveKer_val_mem_GLs
import Theorems.hex_08.hex_3c.Thm_PositivityTheory_Rg_BcB_CG_mul_mem_GLs
import Theorems.hex_f9.hex_5c.Thm_PositivityTheory_Rg_BcB_CG_val_mem_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.GelP
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {M : KMod n} {k : Mat n → (M.V →L[ℂ] M.V)} {val : Inf n → ℂ} {T : ℝ}
namespace PositivityTheory.Rg.BcB.CG.GelP
theorem _root_.solution {F F' : Mat n → M.V} (h : Set.EqOn F F' (GLs n)) {x : Mat n} (hx : x ∈ GLs n) :
    act μ M k F x = act μ M k F' x := by
  unfold act
  exact integral_congr_ae (ae_of_all _ fun t => by
    show k t.val (F (x * t.val)) = k t.val (F' (x * t.val))
    rw [h (GlobalTheory.CompanionTheory.WaveAll.mul_mem_GLs hx (val_mem_GLs t))])
end PositivityTheory.Rg.BcB.CG.GelP
