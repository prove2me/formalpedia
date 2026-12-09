-- Prove2me | solution 1 for GlobalTheory.CuspFrom.OrbitThick.maj_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:37:44.349227+00:00
-- url     : https://prove2.me/submissions/194bf777-b51c-4c80-93cf-1127eebedac7

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_86.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMatMulVec
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_34.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegerApproximationCountHolds
import Definitions.hex_94.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallyComparable
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorant
import Theorems.hex_12.hex_ac.Thm_GlobalTheory_CuspFrom_OrbitThick_maj_smul
import Theorems.hex_9d.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Hf_self
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
import Theorems.hex_34.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_Hf_smul_left
import Theorems.hex_16.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_Hf_smul_right
import Theorems.hex_9f.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_Hf_sub_left
import Theorems.hex_f8.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_maj_smul
import Theorems.hex_48.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_Hf_conj
import Theorems.hex_b3.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_Hf_smul_left
import Theorems.hex_9f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_Hf_smul_right
import Theorems.hex_0a.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_Hf_sub_left
import Theorems.hex_81.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_Hf_sub_right
import Theorems.hex_2c.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_Hf_conj
import Theorems.hex_2d.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_Hf_smul_left
import Theorems.hex_b2.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_Hf_smul_right
import Theorems.hex_e8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_Hf_sub_left
import Theorems.hex_92.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_maj_smul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.OrbitThick
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.CuspFrom.OrbitThick
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (u : Fin r → ℂ) {e : Fin r → ℂ}
    (he : e ≠ 0) (b : ℂ) :
    X.maj x τ (u - b • e) = X.maj x τ (u - (X.Hf x τ u e / X.Hf x τ e e) • e) +
      ‖X.Hf x τ u e / X.Hf x τ e e - b‖ ^ 2 * X.maj x τ e := by
  set a := X.Hf x τ u e / X.Hf x τ e e with ha
  have hee : X.Hf x τ e e ≠ 0 := by
    rw [X.Hf_self hx τ]
    exact_mod_cast (X.maj_pos hx τ he).ne'
  have h1 : X.Hf x τ (u - a • e) e = 0 := by
    rw [MajorantConjugateTransfer.Hf_sub_left, MajorantConjugateTransfer.Hf_smul_left, ha, div_mul_cancel₀ _ hee, sub_self]
  have h2 : X.Hf x τ e (u - a • e) = 0 := by
    rw [← MajorantConjugateTransfer.Hf_conj X hx, h1, map_zero]
  have h3 : u - b • e = (u - a • e) - (b - a) • e := by
    rw [sub_smul]; abel
  apply Complex.ofReal_injective
  rw [h3, ← X.Hf_self hx τ, MajorantConjugateTransfer.Hf_sub_left, MajorantConjugateTransfer.Hf_sub_right X x τ _ (u - a • e),
    MajorantConjugateTransfer.Hf_sub_right X x τ _ (u - a • e), MajorantConjugateTransfer.Hf_smul_right, h1, MajorantConjugateTransfer.Hf_smul_left, h2,
    X.Hf_self hx τ, X.Hf_self hx τ, maj_smul X hx, norm_sub_rev b a]
  push_cast
  ring
end GlobalTheory.CuspFrom.OrbitThick
