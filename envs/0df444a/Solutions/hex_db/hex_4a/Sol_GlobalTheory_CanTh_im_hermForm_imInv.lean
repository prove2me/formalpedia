-- Prove2me | solution 1 for GlobalTheory.CanTh.im_hermForm_imInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:34.413387+00:00
-- url     : https://prove2.me/submissions/2730a2b4-af58-440c-bd1b-6220bfc226e7

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SetIntegralPowEqZeroOfPosFreqEuclidean
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Theorems.hex_4a.hex_2a.Thm_GlobalTheory_CanTh_isSymm_imInv
import Theorems.hex_fd.hex_6b.Thm_GlobalTheory_CanTh_dot_imInv_eq_hermForm_add
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c4.hex_27.Thm_ReciprocityTheory_PTheta_dot_mulVec_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open Complex Matrix Filter Topology ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
variable {g : ℕ}
variable {τ : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CanTh
theorem _root_.solution (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
    (u v u' v' : Fin g → ℝ) :
    (hermForm (imInv τ) ((fun i => (v i : ℂ)) + τ *ᵥ fun i => (u i : ℂ))
      ((fun i => (v' i : ℂ)) + τ *ᵥ fun i => (u' i : ℂ))).im = u ⬝ᵥ v' - v ⬝ᵥ u' := by
  set y := (fun i => (v i : ℂ)) + τ *ᵥ fun i => (u i : ℂ) with hy
  set y' := (fun i => (v' i : ℂ)) + τ *ᵥ fun i => (u' i : ℂ) with hy'
  have h1 := dot_imInv_eq_hermForm_add hp u' v' y
  have h2 := dot_imInv_eq_hermForm_add hp u v y'
  rw [← hy'] at h1
  rw [← hy] at h2
  have h3 := dot_mulVec_symm (isSymm_imInv hs) y y'
  have h4 : hermForm (imInv τ) y' y = starRingEnd ℂ (hermForm (imInv τ) y y') := by
    rw [hermForm, dot_mulVec_symm (isSymm_imInv hs)]
    simp [hermForm, dotProduct, mulVec, imInv]
  have h5 : (y ⬝ᵥ fun i => (u' i : ℂ)) - (y' ⬝ᵥ fun i => (u i : ℂ)) =
      ((v ⬝ᵥ u' - u ⬝ᵥ v' : ℝ) : ℂ) := by
    rw [hy, hy', add_dotProduct, add_dotProduct, dotProduct_comm (τ *ᵥ _), dotProduct_comm (τ *ᵥ _),
      dot_mulVec_symm hs]
    simp [dotProduct, mul_comm]
  have h6 : hermForm (imInv τ) y y' - starRingEnd ℂ (hermForm (imInv τ) y y') =
      2 * I * ((u ⬝ᵥ v' - v ⬝ᵥ u' : ℝ) : ℂ) := by
    rw [← h4]
    push_cast at h5 ⊢
    linear_combination h2 - h1 - h3 - 2 * I * h5
  have h7 := congrArg Complex.im h6
  simp only [sub_im, conj_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat] at h7
  linarith
end GlobalTheory.CanTh
