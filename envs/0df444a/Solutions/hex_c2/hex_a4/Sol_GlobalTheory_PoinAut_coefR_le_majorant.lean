-- Prove2me | solution 1 for GlobalTheory.PoinAut.coefR_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:27:37.419217+00:00
-- url     : https://prove2.me/submissions/db690572-6f77-4300-8620-09c655bb21dd

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_24.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesUnitaryAbsolutelyConvergentModeratStatement
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPos
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientPoincareSeriesIsAutomorphic
import Theorems.hex_4a.hex_0a.Thm_GlobalTheory_PoinAut_one_add_hsn_mul_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_a8.hex_ec.Thm_GlobalTheory_PointAtPlaceHom_infMat_mul
import Theorems.hex_c7.hex_03.Thm_GlobalTheory_PointAtPlaceHom_one_mem_UH
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
noncomputable section
namespace GlobalTheory.PoinAut
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S)
    (v a : ∀ τ, M.H τ) (N : ℕ), (∀ τ, DecayAt M τ (v τ) (a τ) N) → ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : GA D V,
      ‖coefR θ M v a (x * u)‖ ≤ C * (∏ τ, (1 + hsn (cmp θ τ u⁻¹)) ^ N) * ∏ τ, ((1 + hsn (cmp θ τ x)) ^ N)⁻¹ := by
  intro D θ hθ V S M v a N hd
  choose C hC using hd
  have hC0 : ∀ τ, 0 ≤ C τ := fun τ =>
    (mul_nonneg (norm_nonneg _) (pow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _)).trans
      (hC τ 1 (GlobalTheory.PointAtPlaceHom.one_mem_UH _))
  refine ⟨∏ τ, C τ, Finset.prod_nonneg fun τ _ => hC0 τ, fun x u => ?_⟩
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, coefR, norm_prod]
  refine Finset.prod_le_prod (fun τ _ => norm_nonneg _) fun τ _ => ?_
  set A := cmp θ τ (x * u)
  set B := cmp θ τ u⁻¹
  have hx : cmp θ τ x = A * B := by
    show infMat D.sp.cm.sig V.gram (θ τ) x = infMat D.sp.cm.sig V.gram (θ τ) (x * u) * infMat D.sp.cm.sig V.gram (θ τ) u⁻¹
    rw [← GlobalTheory.PointAtPlaceHom.infMat_mul, mul_inv_cancel_right]
  have hA : 0 ≤ hsn A := Real.sqrt_nonneg _
  have hB : 0 ≤ hsn B := Real.sqrt_nonneg _
  have hpos : 0 < (1 + hsn (cmp θ τ x)) ^ N := pow_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)) _
  have hdec := hC τ A (GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V (x * u) τ)
  rw [le_mul_inv_iff₀ hpos, hx]
  calc ‖⟪v τ, M.rep τ A (a τ)⟫_ℂ‖ * (1 + hsn (A * B)) ^ N
      ≤ ‖⟪v τ, M.rep τ A (a τ)⟫_ℂ‖ * ((1 + hsn A) * (1 + hsn B)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _))
          (GlobalTheory.PoinAut.one_add_hsn_mul_le A B) _) (norm_nonneg _)
    _ = (‖⟪v τ, M.rep τ A (a τ)⟫_ℂ‖ * (1 + hsn A) ^ N) * (1 + hsn B) ^ N := by rw [mul_pow, mul_assoc]
    _ ≤ C τ * (1 + hsn B) ^ N := mul_le_mul_of_nonneg_right hdec (pow_nonneg (add_nonneg zero_le_one hB) _)
end GlobalTheory.PoinAut
