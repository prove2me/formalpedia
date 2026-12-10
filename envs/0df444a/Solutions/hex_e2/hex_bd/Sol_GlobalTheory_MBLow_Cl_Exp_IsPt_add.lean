-- Prove2me | solution 1 for GlobalTheory.MBLow.Cl.Exp.IsPt.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T06:07:14.197952+00:00
-- url     : https://prove2.me/submissions/d980773e-e0bf-43fa-b8d6-42a416c8104d

import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_9c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductMulVecEqTransposeMulVec
import Theorems.hex_c0.hex_b5.Thm_GlobalTheory_MBLow_Cl_Exp_leftComponent_add
import Theorems.hex_ac.hex_85.Thm_GlobalTheory_MBLow_Cl_Exp_secondBlock_add
import Theorems.hex_ff.hex_95.Thm_GlobalTheory_MBLow_Cl_Exp_exp_two_pi_add
import Theorems.hex_9f.hex_3b.Thm_GlobalTheory_MBLow_Cl_Exp_cube_val
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_94.hex_95.Thm_GlobalTheory_Ex_Arch_Dict_cube_val
import Theorems.hex_5d.hex_66.Thm_GlobalTheory_Ex_GtValues_c_eq
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_11.hex_19.Thm_GlobalTheory_TorusInvariance_cube_val
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_UnifPoint_div_eq_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.Exp
variable {N : NumD ℂ} {g' r g : ℕ} {bX : Module.Basis (Fin r) ℤ N.X}
variable (d : CD N g' r bX) (σ : Fin g ≃ Fin g' ⊕ Fin r)
namespace GlobalTheory.MBLow.Cl.Exp
namespace IsPt
theorem _root_.solution {Z Z' : Fin g → ℂ} {h h' : N.Gt} (hh : d.IsPt σ Z h) (hh' : d.IsPt σ Z' h') :
    d.IsPt σ (Z + Z') (h * h') := by
  refine ⟨by rw [NumD.Gt.mul_b, hh.1, hh'.1, leftComponent_add, d.ex_add], fun χ => ?_⟩
  have h1 := hh.2 χ
  have h2 := hh'.2 χ
  have h4 := cube_val d (d.t12 *ᵥ co bX χ) (zP σ Z) (zP σ Z')
  rw [NumD.Gt.mul_s, d.c_eq, hh.1, hh'.1, leftComponent_add, secondBlock_add, dotProduct_add, exp_two_pi_add, ← add_assoc]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff (Units.ne_zero _)]
  apply mul_right_cancel₀ (mul_ne_zero (d.fr (d.t12 *ᵥ co bX χ + zP σ Z)).ne_zero (d.fr (d.t12 *ᵥ co bX χ + zP σ Z')).ne_zero)
  linear_combination (d.fr (d.t12 *ᵥ co bX χ + zP σ Z + zP σ Z') * h'.s χ * d.fr (d.t12 *ᵥ co bX χ + zP σ Z')) * h1 +
    (d.fr (d.t12 *ᵥ co bX χ + zP σ Z + zP σ Z') * Complex.exp (2 * Real.pi * Complex.I * (co bX χ ⬝ᵥ tP σ Z)) *
      d.fr (d.t12 *ᵥ co bX χ) * d.fr (zP σ Z)) * h2 -
    (Complex.exp (2 * Real.pi * Complex.I * (co bX χ ⬝ᵥ tP σ Z)) *
      Complex.exp (2 * Real.pi * Complex.I * (co bX χ ⬝ᵥ tP σ Z')) * d.fr (d.t12 *ᵥ co bX χ)) * h4
end IsPt
end GlobalTheory.MBLow.Cl.Exp
