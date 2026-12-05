-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.trace_symp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:31.681109+00:00
-- url     : https://prove2.me/submissions/bb034dfc-4813-43a3-b810-b408e214f896

import Mathlib
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_89.hex_90.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseG
import Definitions.hex_fb.hex_89.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseM
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_ThK_Dbl_Dense_ext_trace
import Theorems.hex_52.hex_7e.Thm_GlobalTheory_ThK_Dbl_Dense_hTens_tr
import Theorems.hex_09.hex_4e.Thm_GlobalTheory_ThK_Dbl_Dense_map_incM
import Theorems.hex_f7.hex_1a.Thm_GlobalTheory_ThK_Dbl_Dense_piInf_cA
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_ThK_Dbl_Dense_trace_evI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ThK.Dbl.Dense
open GlobalTheory.CompanionTheory.CMAdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
theorem solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (u v : Matrix (Fin n) (Fin d) (AE F E)) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F (symp (cA σ) (-1) (incM F X.J) (incM F W.J) u v)) =
      ∑ w, -(2 * (hf (X.J.map (τ w).1) (W.J.map (τ w).1) (u.map (piInf (τ w))) (v.map (piInf (τ w)))).re) := by
  rw [trace_evI h.1]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : (v.map (cA σ)).map (piInf (τ w)) = (v.map (piInf (τ w))).map star := by
    ext i j
    exact piInf_cA h _ _
  rw [symp, ext_trace h (τ w), piInf_cA h, neg_one_mul, map_neg, hTens_tr,
    AddMonoidHom.map_trace (piInf (τ w)), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    Matrix.transpose_map, map_incM, map_incM, e, ← hf]
  simp
  ring
