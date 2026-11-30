-- Prove2me | solution 1 for GlobalTheory.LeviZero.dmin_cpt_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:15.528054+00:00
-- url     : https://prove2.me/submissions/191160bd-2789-4bea-a9c7-68f7d6f8383b

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Theorems.hex_94.hex_c3.Thm_GlobalTheory_LeviZero_gram_cpt_apply
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.LeviZero
open Filter
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.LeviZero
theorem _root_.solution {x0 : Frame X.Ψ r} (ho : IsOrth X x0) (z : V (nd X)) (τ : X.Ψ)
    (i : Fin (r + 1)) : conj (dmin X.Gm (cpt X x0 z) τ i) = dmin X.Gm (cpt X x0 z) τ i := by
  unfold dmin lminor
  rw [RingHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext b c
  simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.submatrix_apply, gram_cpt_apply X ho, map_sum, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]
  exact Finset.sum_congr rfl fun a _ => by ring
end GlobalTheory.LeviZero
