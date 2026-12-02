-- Prove2me | solution 1 for GlobalTheory.Dict.ColVac.prod_hAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:34:44.059517+00:00
-- url     : https://prove2.me/submissions/03d443a4-6e92-44a8-9488-6b6a9e802a9c

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactor
import Theorems.hex_b3.hex_65.Thm_GlobalTheory_Dict_ColVac_dblz_hAct
import Theorems.hex_1c.hex_fe.Thm_P2M_GlobalTheory_Dict_ColVac_dblz__hAct_db0da1bdafec
import Theorems.hex_56.hex_11.Thm_GlobalTheory_Dict_ColVac_sum_rows_eq_trace
import Theorems.hex_26.hex_60.Thm_GlobalTheory_Dict_ColVac_map_unitary
import Theorems.hex_42.hex_ba.Thm_GlobalTheory_Dict_ColVac_kZero_hAct
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_85.hex_8b.Thm_GlobalTheory_SW_HAct_left_inv
import Theorems.hex_2b.hex_20.Thm_GlobalTheory_SW_HermComp_map_unitary
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict.ColVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
variable (X : Data E r) (idx : Fin g ≃ X.Ψ × Fin r)
private theorem sum_unitary_mul_dotProduct_mulVec_eq (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ * H = 1) (a b : Matrix (Fin n) (Fin r) ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) : ∑ k, (H * a) k ⬝ᵥ M *ᵥ (Hᴴᵀ * b) k = ∑ k, a k ⬝ᵥ M *ᵥ b k := by
  rw [sum_rows_eq_trace, sum_rows_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (H * a * M * bᵀ) Hᴴ]
  simp only [← Matrix.mul_assoc, hH, Matrix.one_mul]
private theorem sum_quadratic_linear_unitary_mul_rows_eq (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ * H = 1) (Y D D' : Matrix (Fin n) (Fin r) ℂ)
    (Zm : Matrix (Fin r) (Fin r) ℂ) :
    ∑ k, ((H * Y) k ⬝ᵥ Zm *ᵥ (H * Y)ᴴᵀ k + (H * Y) k ⬝ᵥ (Hᴴᵀ * D) k + (H * D') k ⬝ᵥ (H * Y)ᴴᵀ k) =
      ∑ k, (Y k ⬝ᵥ Zm *ᵥ Yᴴᵀ k + Y k ⬝ᵥ D k + D' k ⬝ᵥ Yᴴᵀ k) := by
  have t1 := sum_unitary_mul_dotProduct_mulVec_eq H hH Y Yᴴᵀ Zm
  have t2 := sum_unitary_mul_dotProduct_mulVec_eq H hH Y D 1
  have t3 := sum_unitary_mul_dotProduct_mulVec_eq H hH D' Yᴴᵀ 1
  simp only [Matrix.one_mulVec] at t2 t3
  rw [Matrix.conjTranspose_mul, Matrix.transpose_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, t3]
private theorem thH_unitary_translate_eq {h : Matrix (Fin n) (Fin n) E} (hu : ccT h * h = 1)
    {ψ ψ' : Matrix (Fin n) (Fin r) E → ℂ} (e : ∀ y, ψ' (h * y) = ψ y) (Z : CM X.Ψ r r) (D D' : CM X.Ψ n r) :
    thH X.Ψ ψ' Z (fun τ => (h.map τ.1)ᴴᵀ * D τ) (fun τ => h.map τ.1 * D' τ) = thH X.Ψ ψ Z D D' := by
  have hh : h * ccT h = 1 := mul_eq_one_comm.mp hu
  let eqv : Matrix (Fin n) (Fin r) E ≃ Matrix (Fin n) (Fin r) E :=
    { toFun := fun y => h * y
      invFun := fun y => ccT h * y
      left_inv := fun y => by simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
      right_inv := fun y => by simp only [← Matrix.mul_assoc, hh, Matrix.one_mul] }
  unfold thH
  rw [← eqv.tsum_eq]
  refine tsum_congr fun y => ?_
  change ψ' (h * y) * _ = _
  rw [e y]
  congr 3
  unfold expo
  refine Finset.sum_congr rfl fun τ _ => ?_
  have := sum_quadratic_linear_unitary_mul_rows_eq (h.map τ.1) (map_unitary hu τ.1) (y.map τ.1) (D τ) (D' τ) (Z τ)
  rw [← Matrix.map_mul] at this
  exact this
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
end GlobalTheory.Dict.ColVac
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ColVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
variable (X : Data E r) (idx : Fin g ≃ X.Ψ × Fin r)
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
namespace GlobalTheory.Dict.ColVac
theorem _root_.solution {h : Matrix (Fin n) (Fin n) E} (hu : ccT h * h = 1) {φ₁ φ₂ φ₁' φ₂' : TF n g}
    {ψ ψ' : Matrix (Fin n) (Fin r) E → ℂ} (d : IsDbl X bas idx φ₁ φ₂ ψ) (d' : IsDbl X bas idx φ₁' φ₂' ψ')
    (e : ∀ y, ψ' (h * y) = ψ y) {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom)
    (z₁ z₂ : Fin n → Fin g → ℂ) :
    thA X bas idx φ₁' x₁ (Dict.hAct X idx h z₁) * conj (thA X bas idx φ₂' x₂ (Dict.hAct X idx h z₂)) =
      thA X bas idx φ₁ x₁ z₁ * conj (thA X bas idx φ₂ x₂ z₂) := by
  have h1 := d' x₁ h₁ x₂ h₂ (Dict.hAct X idx h z₁) (fun k i => conj (Dict.hAct X idx h z₂ k i))
  have h2 := d x₁ h₁ x₂ h₂ z₁ (fun k i => conj (z₂ k i))
  simp only [Complex.conj_conj] at h1 h2
  rw [h1, h2, kZero_hAct X idx hu x₁ x₂ z₁ z₂]
  congr 1
  rw [show dblz X idx x₁ x₂ (Dict.hAct X idx h z₁) (fun k i => conj (Dict.hAct X idx h z₂ k i)) =
      fun τ => (h.map τ.1)ᴴᵀ * dblz X idx x₁ x₂ z₁ (fun k i => conj (z₂ k i)) τ from
      funext (dblz_hAct X idx h x₁ x₂ z₁ z₂),
    show dblz' X idx x₁ x₂ (Dict.hAct X idx h z₁) (fun k i => conj (Dict.hAct X idx h z₂ k i)) =
      fun τ => h.map τ.1 * dblz' X idx x₁ x₂ z₁ (fun k i => conj (z₂ k i)) τ from
      funext (dblz'_hAct X idx h x₁ x₂ z₁ z₂)]
  exact thH_unitary_translate_eq X hu e _ _ _
end GlobalTheory.Dict.ColVac
