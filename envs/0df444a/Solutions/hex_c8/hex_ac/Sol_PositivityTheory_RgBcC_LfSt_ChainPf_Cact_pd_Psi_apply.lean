-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.ChainPf.Cact.pd_Psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:27:31.497857+00:00
-- url     : https://prove2.me/submissions/4ae67724-17e0-468e-94f5-33455412b399

import Definitions.hex_de.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfSt
import Definitions.hex_2d.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCactA
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_22.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCactB
import Theorems.hex_c9.hex_97.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cact_contDiffOn_Psi
import Theorems.hex_27.hex_3f.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cact_hasFDerivAt_Psi_slice
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_inv
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_lg
import Theorems.hex_86.hex_57.Thm_GlobalTheory_CompanionTheory_LengthGL_differentiableAt_inv
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_CompanionTheory_LengthGL_fderiv_inv_mul
import Theorems.hex_b0.hex_4a.Thm_GlobalTheory_CompanionTheory_LengthGL_isCompact_G
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_LengthGL_isOpen_GLs
import Theorems.hex_77.hex_09.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_mul_le
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_CompanionTheory_LengthGL_mem_GLs_val
import Theorems.hex_75.hex_f6.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cact_hasFDerivAt_pd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Metric Set
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.ChainPf PositivityTheory.RgBcC.LfSt.ChainPf.Cact
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.LengthGL (isOpen_GLs contDiffOn_inv mem_GLs_val isCompact_G lg_mul_le fderiv_inv_mul
  differentiableAt_inv contDiffOn_lg)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
namespace PositivityTheory.RgBcC.LfSt.ChainPf.Cact
theorem _root_.solution (E : KMod n) {k : Mat n → (E.V →L[ℂ] E.V)} (f : Mat n → E.V) (hk : ContDiffOn ℝ ∞ k (GLs n))
    (hf : ContDiffOn ℝ ∞ f (GLs n)) {x z : Mat n} (hx : x ∈ GLs n) (hz : z ∈ GLs n) (X : Mat n) :
    pd (Psi k f) (x, z) (x * X) = Ld X k (x⁻¹ * z) (f z) := by
  have h1 := hasFDerivAt_pd isOpen_GLs isOpen_GLs (contDiffOn_Psi hk hf) hx hz
  have key : pd (Psi k f) (x, z) (x * X) =
      (fderiv ℝ k (x⁻¹ * z) (mulR z (fderiv ℝ (fun y : Mat n => y⁻¹) x (x * X)))) (f z) := by
    rw [h1.unique (hasFDerivAt_Psi_slice f hk hx hz)]
    rfl
  rw [key, fderiv_inv_mul hx X]
  have : mulR z (-(X * x⁻¹)) = -(X * (x⁻¹ * z)) := by
    show -(X * x⁻¹) * z = -(X * (x⁻¹ * z))
    rw [neg_mul, Matrix.mul_assoc]
  rw [this, map_neg]
  rfl
end PositivityTheory.RgBcC.LfSt.ChainPf.Cact
