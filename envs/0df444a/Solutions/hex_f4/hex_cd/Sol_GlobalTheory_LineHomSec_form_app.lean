-- Prove2me | solution 1 for GlobalTheory.LineHomSec.form_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:11.168175+00:00
-- url     : https://prove2.me/submissions/ee688600-8e5f-4869-a538-9f1b9bff00e5

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ec.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecDetDualTensorSupport
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_a3.hex_29.Thm_GlobalTheory_HermFrame_form_smul_left
import Theorems.hex_18.hex_41.Thm_GlobalTheory_Met_conj_form
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_70.hex_56.Thm_GlobalTheory_Met_form_resM
import Theorems.hex_e4.hex_a3.Thm_GlobalTheory_Met_form_smul_left
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineHomSec
variable {X : Scheme.{0}} {F Q : X.Modules} {U V W : X.Opens}
variable (s : F ⟶ Q)
variable {k : Type} [CommRing k] {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.LineHomSec
theorem _root_.solution (h : Met p σ Q 1) (c' : Chart F 1) (c : Chart Q 1) {y : CxPts p σ}
    (hy' : y ∈ ptsIn p σ c'.U) (hy : y ∈ ptsIn p σ c.U) :
    (h.form (s.app c'.U (c'.e 0)) (s.app c'.U (c'.e 0)) y).re =
      ‖ev p σ _ (coef s c' c) y‖ ^ 2 * (h.G c y).det.re := by
  have hW := mem_ptsIn_inf.2 ⟨hy', hy⟩
  rw [← h.form_resM _ _ inf_le_left hW, ← app_resM, app_frame s c' c inf_le_left inf_le_right,
    LB.resG_self, h.form_smul_left, ← h.conj_form, h.form_smul_left, map_mul, h.conj_form,
    h.form_resM _ _ _ hW, h.form_frame c hy, ← mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.normSq_eq_norm_sq, Matrix.det_fin_one]
end GlobalTheory.LineHomSec
