-- Prove2me | solution 1 for GlobalTheory.TorusInv.mapped
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:33:06.060781+00:00
-- url     : https://prove2.me/submissions/b627e2cc-a454-4a0f-832d-65bb58ed28dc

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTorusElementRealComponentsOfFrameStatement
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementDualFrameRowsEigenInverseStatement
import Definitions.hex_32.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameConjugateGramInvStatement
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTorusElementInvFinitePartOneDualFrameEigen
import Theorems.hex_37.hex_f2.Thm_GlobalTheory_TorusInv_dual_mul_compl
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_36.hex_aa.Thm_GlobalTheory_T_torusElement_dualFrameRows_eigen_inverse
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TorusInv
namespace GlobalTheory.TorusInv
theorem _root_.solution {E : Type} [CommRing E] (f : E →+* ℂ) {m r : ℕ} (X Y : Matrix (Fin m) (Fin r) E)
    (X' Y' : Matrix (Fin r) (Fin m) E) (xx : X' * X = 0) (yy : Y' * Y = 0) (xy : X' * Y = 1) (yx : Y' * X = 1)
    (t : Fin r → ℝ) (ht : ∀ i, 0 < t i) (A B : Matrix (Fin m) (Fin m) ℂ)
    (hX : A * X.map f = X.map f * Matrix.diagonal (fun i => ((t i : ℝ) : ℂ)))
    (hY : A * Y.map f = Y.map f * Matrix.diagonal (fun i => ((t i : ℝ) : ℂ)⁻¹))
    (hz : ∀ z : Fin m → E, X' *ᵥ z = 0 → Y' *ᵥ z = 0 → A *ᵥ (fun i => f (z i)) = fun i => f (z i))
    (hAB : A * B = 1) :
    Y'.map f * B = Matrix.diagonal (fun i => ((t i : ℝ) : ℂ)⁻¹) * Y'.map f ∧
    X'.map f * B = Matrix.diagonal (fun i => ((t i : ℝ) : ℂ)) * X'.map f ∧
    (1 - X * Y' - Y * X').map f * B = (1 - X * Y' - Y * X').map f := by
  have hP : (1 - X * Y' - Y * X').map f = 1 - X.map f * Y'.map f - Y.map f * X'.map f := by
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_one _ (map_zero f) (map_one f)]
  obtain ⟨k1, k2⟩ := dual_mul_compl X Y X' Y' xx yy xy yx
  have hA : A * (1 - X * Y' - Y * X').map f = (1 - X * Y' - Y * X').map f := by
    ext i j
    have := hz (fun k => (1 - X * Y' - Y * X' : Matrix (Fin m) (Fin m) E) k j)
      (by funext a; exact congrFun (congrFun k1 a) j) (by funext a; exact congrFun (congrFun k2 a) j)
    exact congrFun this i
  have hne : ∀ i, ((t i : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (ht i).ne'
  rw [hP] at hA ⊢
  refine GlobalTheory.T.torusElement_dualFrameRows_eigen_inverse ℂ m r (X.map f) (Y.map f) (X'.map f) (Y'.map f) _ _ A B ?_ ?_ ?_ ?_ ?_ ?_ hX hY hA hAB
  · rw [← Matrix.map_mul, xx, Matrix.map_zero _ (map_zero f)]
  · rw [← Matrix.map_mul, yy, Matrix.map_zero _ (map_zero f)]
  · rw [← Matrix.map_mul, xy, Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, yx, Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hne i)
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hne i)
end GlobalTheory.TorusInv
