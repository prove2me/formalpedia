-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.contDiffOn_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:47.524557+00:00
-- url     : https://prove2.me/submissions/570fd171-5cd0-4d88-9165-6e62c9ed3bc1

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_schur_posDef
import Theorems.hex_3a.hex_f0.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_mat
import Theorems.hex_11.hex_94.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_entry
import Theorems.hex_58.hex_61.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_root
import Theorems.hex_87.hex_b6.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_col
import Theorems.hex_0c.hex_9d.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_schur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Chol
variable {n m k : ℕ}
namespace GlobalTheory.CompanionTheory.ConeHaar.Chol
theorem _root_.solution {σ : Mat n → Mat n} (hσ : ContDiffOn ℝ ∞ σ {P | P.PosDef}) :
    ContDiffOn ℝ ∞ (step σ) {P | P.PosDef} := by
  refine contDiffOn_mat fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_root
  · exact contDiffOn_const
  · exact contDiffOn_col i
  · exact contDiffOn_entry (hσ.comp contDiffOn_schur fun _ hP => schur_posDef hP) i j
end GlobalTheory.CompanionTheory.ConeHaar.Chol
