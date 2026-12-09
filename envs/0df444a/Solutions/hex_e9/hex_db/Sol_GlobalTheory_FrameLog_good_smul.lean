-- Prove2me | solution 1 for GlobalTheory.FrameLog.good_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:42:06.4414+00:00
-- url     : https://prove2.me/submissions/05a960a4-7951-4f7c-9363-2a7f9b9a3fb9

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_56.hex_07.Thm_GlobalTheory_FrameLog_det_one_add_cut
import Theorems.hex_d5.hex_56.Thm_GlobalTheory_FrameLog_quad_cut
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)
variable {X}
namespace GlobalTheory.FrameLog
theorem _root_.solution {τ : X.Ψ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : FD.gram τ.1 X.Gm P = diagonal fun a : Fin N => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ)) {W : Matrix (Fin N) (Fin N) ℂ}
    (h : Good X τ (P * (1 + (1 - pr N X.p0) * W * pr N X.p0))) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Good X τ (P * (1 + (1 - pr N X.p0) * (t • W) * pr N X.p0)) := by
  refine ⟨?_, fun v hv0 hv => ?_⟩
  · have := h.1
    rw [det_mul] at this ⊢
    exact mul_ne_zero (left_ne_zero_of_mul this) (det_one_add_cut _ _)
  · have h2 := h.2 v hv0 hv
    have h3 := quad_cut hP W 1 hv
    rw [one_smul] at h3
    rw [h3] at h2
    rw [quad_cut hP W t hv]
    have h4 : 0 ≤ ∑ i, Complex.normSq ((((1 - pr N X.p0) * W * pr N X.p0) *ᵥ v) i) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h5 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
end GlobalTheory.FrameLog
