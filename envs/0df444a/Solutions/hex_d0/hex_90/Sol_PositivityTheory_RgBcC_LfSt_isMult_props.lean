-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.isMult_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:11:21.858896+00:00
-- url     : https://prove2.me/submissions/4caca33e-df1c-4426-9952-db443ea54e60

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_97.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_TwMemGLs
import Theorems.hex_f4.hex_93.Thm_PositivityTheory_RgBcC_LfSt_mem_GLs_mul
import Theorems.hex_d5.hex_0b.Thm_PositivityTheory_RgBcC_LfSt_unitary_mem_GLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter
open scoped ContDiff ComplexConjugate Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.LfSt
theorem _root_.solution [MeasurableSpace (G n)] {μ : Measure (G n)} {E : KMod n} {k : Mat n → (E.V →L[ℂ] E.V)}
    {val : Inf n → ℂ} {T : ℝ} (h : IsMult μ E k val T) :
    ContDiffOn ℝ ∞ k (GLs n) ∧
      ∀ y ∈ GLs n, ∀ k₁ k₂ : Matrix.unitaryGroup (Fin n) ℂ, k (k₁.1 * y * k₂.1) = E.ρ k₁ * k y * E.ρ k₂ := by
  obtain ⟨m, c, w, g, ks, hks, hk, -⟩ := h
  refine ⟨?_, fun y hy k₁ k₂ => ?_⟩
  · have hs : ContDiffOn ℝ ∞ (fun y => ∑ i, c i • ks i y) (GLs n) :=
      ContDiffOn.sum fun i _ => ((hks i).2.1).const_smul (c i)
    exact hs.congr fun y hy => hk y hy
  · have hy' : k₁.1 * y * k₂.1 ∈ GLs n := mem_GLs_mul (mem_GLs_mul (unitary_mem_GLs k₁) hy) (unitary_mem_GLs k₂)
    rw [hk _ hy', hk y hy, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hks i).2.2.2.1 y hy k₁ k₂, mul_smul_comm, smul_mul_assoc]
end PositivityTheory.RgBcC.LfSt
