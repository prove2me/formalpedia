-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.exists_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:06:57.601142+00:00
-- url     : https://prove2.me/submissions/fed6c0e6-89ee-44f7-869e-1298f1185834

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
import Theorems.hex_49.hex_fd.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_le
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.CalcPAux
variable {p : ℕ} [Fact p.Prime]
variable (dK : ℕ) (ι : ℂ ≃+* ℂ_[p])
variable {dK}
namespace Formalism.L2.Th1.Top.CalcPAux
theorem _root_.solution (h5 : 5 ≤ p) {a b : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∃ k : ℤ, ‖(k : ℂ_[p])‖ = 1 ∧ ‖a - (k : ℂ_[p])‖ = 1 ∧ ‖b - (k : ℂ_[p])‖ = 1 := by
  have hsmall : ∀ z : ℤ, z ≠ 0 → z.natAbs < 5 → ‖(z : ℂ_[p])‖ = 1 := by
    intro z hz hlt
    apply normZ_one
    intro hd
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hz) (Int.natCast_dvd.1 hd)
    omega
  have sub_le : ∀ x y : ℂ_[p], ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    intro x y
    rw [sub_eq_add_neg, ← norm_neg y]
    exact IsUltrametricDist.norm_add_le_max _ _
  have excl : ∀ (x : ℂ_[p]) (j k : ℤ), ‖((j - k : ℤ) : ℂ_[p])‖ = 1 →
      ¬ (‖x - (j : ℂ_[p])‖ < 1 ∧ ‖x - (k : ℂ_[p])‖ < 1) := by
    rintro x j k h ⟨h1, h2⟩
    have e : ((j - k : ℤ) : ℂ_[p]) = (x - (k : ℂ_[p])) - (x - (j : ℂ_[p])) := by
      push_cast
      ring
    rw [e] at h
    have h3 := sub_le (x - (k : ℂ_[p])) (x - (j : ℂ_[p]))
    rw [h] at h3
    exact absurd h3 (not_le.2 (max_lt h2 h1))
  have le1 : ∀ (x : ℂ_[p]) (k : ℤ), ‖x‖ ≤ 1 → ‖x - (k : ℂ_[p])‖ ≤ 1 := fun x k hx =>
    (sub_le _ _).trans (max_le hx (normZ_le k))
  have a12 := excl a 1 2 (hsmall _ (by decide) (by decide))
  have a13 := excl a 1 3 (hsmall _ (by decide) (by decide))
  have a23 := excl a 2 3 (hsmall _ (by decide) (by decide))
  have b12 := excl b 1 2 (hsmall _ (by decide) (by decide))
  have b13 := excl b 1 3 (hsmall _ (by decide) (by decide))
  have b23 := excl b 2 3 (hsmall _ (by decide) (by decide))
  have hk : ∃ k : ℤ, k ≠ 0 ∧ k.natAbs < 5 ∧ ¬ ‖a - (k : ℂ_[p])‖ < 1 ∧ ¬ ‖b - (k : ℂ_[p])‖ < 1 := by
    by_cases A1 : ‖a - ((1 : ℤ) : ℂ_[p])‖ < 1
    · by_cases B2 : ‖b - ((2 : ℤ) : ℂ_[p])‖ < 1
      · exact ⟨3, by decide, by decide, fun h => a13 ⟨A1, h⟩, fun h => b23 ⟨B2, h⟩⟩
      · exact ⟨2, by decide, by decide, fun h => a12 ⟨A1, h⟩, B2⟩
    · by_cases B1 : ‖b - ((1 : ℤ) : ℂ_[p])‖ < 1
      · by_cases A2 : ‖a - ((2 : ℤ) : ℂ_[p])‖ < 1
        · exact ⟨3, by decide, by decide, fun h => a23 ⟨A2, h⟩, fun h => b13 ⟨B1, h⟩⟩
        · exact ⟨2, by decide, by decide, A2, fun h => b12 ⟨B1, h⟩⟩
      · exact ⟨1, by decide, by decide, A1, B1⟩
  obtain ⟨k, k0, k5, hak, hbk⟩ := hk
  exact ⟨k, hsmall k k0 k5, le_antisymm (le1 a k ha) (not_lt.1 hak),
    le_antisymm (le1 b k hb) (not_lt.1 hbk)⟩
end Formalism.L2.Th1.Top.CalcPAux
