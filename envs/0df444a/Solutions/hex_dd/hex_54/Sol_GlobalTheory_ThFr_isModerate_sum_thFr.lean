-- Prove2me | solution 1 for GlobalTheory.ThFr.isModerate_sum_thFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:18:47.76815+00:00
-- url     : https://prove2.me/submissions/eefc44eb-2ed1-4e9d-8f66-1f4038927ee6

import Mathlib
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeL2PrincipalTorus
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Theorems.hex_19.hex_7c.Thm_GlobalTheory_FJZero_isModerate_of_le_one_add_inv
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv GT lat Hf)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {g : ℕ}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
variable {q0 : ℕ} (hr : X.p0 + q0 = r) {n : ℕ} (a b : Fin n → Fin g → ℝ)
  {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ} {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
namespace GlobalTheory.ThFr
theorem _root_.solution (hs : IsSympl X bas) (hn : Even n) {J : Type*} (s : Finset J) (t : J → ℂ)
    (a b : J → Fin n → Fin g → ℝ) {P : J → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
    (hP : ∀ j ∈ s, P j ∈ Harm.rowHighest ℂ c c') :
    X.IsModerate (wtOf X hr c c' n)
      fun x => ∑ j ∈ s, t j * thFr X hr bas idx n (a j) (b j) (P j) x := by
  choose! C hC using fun j hj => exists_pnorm_thFr_le idx hr (a j) (b j) hs hn (hP j hj)
  refine FJZero.isModerate_of_le_one_add_inv X _ _ (∑ j ∈ s, ‖t j‖ * C j) (g * n : ℕ) fun x hx => ?_
  rw [Real.rpow_natCast, Finset.sum_mul, Data.pnorm]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j hj x hx) (norm_nonneg _)
end GlobalTheory.ThFr
