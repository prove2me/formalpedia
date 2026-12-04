-- Prove2me | solution 1 for PositivityTheory.RgJS.cauchy_of_local_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:31:19.283599+00:00
-- url     : https://prove2.me/submissions/47980c64-2bc5-4967-bc10-d431d4ef9ee1

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_da.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLocalisation_PolyMulGaussianLeConst
import Theorems.hex_95.hex_da.Thm_PositivityTheory_RgJS_CauchySplitting_main
import Theorems.hex_40.hex_ab.Thm_PositivityTheory_RgJS_CauchySplitting_poly_mul_gaussian_le_const
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Classical
open PositivityTheory PositivityTheory.RgJS
open CauchySplitting
namespace PositivityTheory.RgJS
theorem _root_.solution : CauchyLoc → PrimeOff → CAUCHY := by
  intro hC hP E _ _ S m k α β s hkm hα hβ hs
  have hq := hP E S
  set F : Off E S → (Fin k → ℤ) → ℂ := fun w l => loc (nq w) (α w) (β w) s l with hF
  have hloc := fun w : Off E S => hC m k (nq w) (α w) (β w) s hkm (hq.two w) (hα w) (hβ w) (by linarith)
  set σ := s.re with hσ
  have hx : ∀ w : Off E S, 0 ≤ (nq w : ℝ) ^ (1 - σ) ∧ (nq w : ℝ) ^ (1 - σ) ≤ 1 / 2 := fun w => by
    have h2 : (2 : ℝ) ≤ nq w := by exact_mod_cast hq.two w
    refine ⟨Real.rpow_nonneg (by linarith) _, ?_⟩
    calc (nq w : ℝ) ^ (1 - σ) ≤ (nq w : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (nq w : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hge : ∀ w, 1 ≤ ∑' l, ‖F w l‖ := fun w => by
    have := (hloc w).2.2.1.le_tsum 0 (fun _ _ => norm_nonneg _)
    rwa [(hloc w).1, norm_one] at this
  have ht : Summable fun w => (∑' l, ‖F w l‖) - 1 := by
    refine Summable.of_nonneg_of_le (fun w => by linarith [hge w]) (fun w => ?_)
      ((hq.conv (σ - 1) (by linarith)).mul_left (2 * ((m * m : ℕ) : ℝ) * 2 ^ (m * m)))
    have e : (nq w : ℝ) ^ (-(σ - 1)) = (nq w : ℝ) ^ (1 - σ) := by congr 1; ring
    rw [e]
    exact (sub_le_sub_right (hloc w).2.2.2 1).trans (poly_mul_gaussian_le_const (m * m) _ (hx w).1 (hx w).2)
  obtain ⟨h1, h2⟩ := main F (fun w => (hloc w).1) (fun w => (hloc w).2.2.1) ht
  refine ⟨h1, ?_⟩
  have e : LS S α β s = ∏' w, ∑' l, F w l := by
    unfold LS eul
    congr 1
    funext w
    exact ((hloc w).2.1.tsum_eq).symm
  rw [e]
  exact h2
end PositivityTheory.RgJS
