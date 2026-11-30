-- Prove2me | solution 1 for HcInf.dens_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:43.537081+00:00
-- url     : https://prove2.me/submissions/cee038f1-bf2e-429a-8125-5469996ca7e5

import Definitions.hex_cd.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousAdelicGL2Det
import Definitions.hex_8b.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHua
import Theorems.hex_bc.hex_81.Thm_HcInf_nH_unit
import Theorems.hex_52.hex_42.Thm_HcInf_tauL_val
import Theorems.hex_fb.hex_6d.Thm_HcInf_card_PQ
import Theorems.hex_53.hex_21.Thm_HcInf_norm_det_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HcInf
open HcS.BasicNotions Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P Q : ℕ}
local notation "Mat" => Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ
namespace HcInf
theorem _root_.solution (h : UpqT P Q) (x : lieU P Q) (hx : x ∈ D0 P Q)
    (hu : IsUnit (UpqT.mat (h * cayF P Q x) + 1).det) (j : ℝ)
    (hj : |j| = ‖(chA h (x : Mat)).det‖ ^ (P + Q) * ‖(chB h (x : Mat)).det‖ ^ (P + Q)) :
    ENNReal.ofReal |j| * rhoH P Q (tauL h x) = rhoH P Q x := by
  have hB : IsUnit ((1 + 1) - (x : Mat)).det := hx
  have hN : IsUnit (nH h (x : Mat)).det := nH_unit h x hx hu
  have hcard : Fintype.card (Fin P ⊕ Fin Q) = P + Q := card_PQ
  have hmat := norm_det_mat h
  have hdA : (chA h (x : Mat)).det = (4 : ℂ) ^ (P + Q) * ((1 + 1) - (x : Mat)).det *
      ((nH h (x : Mat)).det)⁻¹ * (UpqT.mat h).det * (((1 + 1) - (x : Mat)).det)⁻¹ := by
    simp only [chA, Matrix.det_smul, Matrix.det_mul, Matrix.det_nonsing_inv, hcard, Ring.inverse_eq_inv']
    ring
  have hdB : (chB h (x : Mat)).det = (4 : ℂ) ^ (P + Q) * ((nH h (x : Mat)).det)⁻¹ := by
    simp only [chB, Matrix.det_smul, Matrix.det_nonsing_inv, hcard, Ring.inverse_eq_inv']
  have hdτ : ((1 + 1) - ((tauL h x : lieU P Q) : Mat)).det =
      (4 : ℂ) ^ (P + Q) * ((1 + 1) - (x : Mat)).det * ((nH h (x : Mat)).det)⁻¹ := by
    rw [tauL_val h x hx hu, sub_sub_cancel, Matrix.det_smul, Matrix.det_mul, Matrix.det_nonsing_inv, hcard,
      Ring.inverse_eq_inv']
    ring
  have ha : ‖((1 + 1) - (x : Mat)).det‖ ≠ 0 := norm_ne_zero_iff.2 hB.ne_zero
  have hn : ‖(nH h (x : Mat)).det‖ ≠ 0 := norm_ne_zero_iff.2 hN.ne_zero
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have alg : ∀ (c a n : ℝ), c ≠ 0 → a ≠ 0 → n ≠ 0 → ∀ N : ℕ,
      (c * a * n⁻¹ * 1 * a⁻¹) ^ N * (c * n⁻¹) ^ N * ((c * a * n⁻¹)⁻¹) ^ (2 * N) = a⁻¹ ^ (2 * N) := by
    intro c a n hc ha hn N
    have e1 : c * a * n⁻¹ * 1 * a⁻¹ = c * n⁻¹ := by field_simp
    have e2 : (c * a * n⁻¹)⁻¹ = (c * n⁻¹)⁻¹ * a⁻¹ := by
      rw [show c * a * n⁻¹ = (c * n⁻¹) * a by ring, mul_inv]
    have hx : c * n⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hn)
    rw [e1, e2, ← pow_add, ← two_mul, mul_pow (c * n⁻¹)⁻¹ a⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx,
      one_pow, one_mul]
  have key : (‖(chA h (x : Mat)).det‖ ^ (P + Q) * ‖(chB h (x : Mat)).det‖ ^ (P + Q)) *
      ‖((1 + 1) - ((tauL h x : lieU P Q) : Mat)).det‖⁻¹ ^ (2 * (P + Q)) =
      ‖((1 + 1) - (x : Mat)).det‖⁻¹ ^ (2 * (P + Q)) := by
    rw [hdA, hdB, hdτ]
    simp only [norm_mul, norm_pow, norm_inv, h4, hmat]
    exact alg _ _ _ (by positivity) ha hn _
  unfold rhoH
  rw [hj, ← ENNReal.ofReal_mul (by positivity), key]
end HcInf
