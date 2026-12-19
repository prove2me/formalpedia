-- Prove2me | solution 1 for CVQKD.Operator.lintegral_column_eq_unordered
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:12.140742+00:00
-- url     : https://prove2.me/submissions/7ff56f07-dbdc-4417-97a5-751946203690

import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Theorems.hex_1b.hex_ed.Thm_CVQKD_Operator_lintegral_interlacing
import Theorems.hex_5d.hex_e9.Thm_CVQKD_Operator_lintegral_radial_quadrant_eq_twice_ordered

noncomputable section

section
/-! Focused real eigenvalue coordinates for the complex two-column Gram integral.
The input u is the squared norm of the nonzero first column. The ordered
eigenvalues x>u>y>0 map to the two positive squared column coordinates. -/

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
namespace CVQKD.Operator

private theorem radialColumnMap_injOn {u : ℝ} (hu : 0 < u) :
    InjOn (radialColumnMap u) (radialColumnDomain u) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ he
  simp only [mem_Ioi, mem_Ioo] at hx hy hx' hy'
  have hs := radialColumnMap_sum hu.ne' (x,y)
  have hs' := radialColumnMap_sum hu.ne' (x',y')
  have hp := radialColumnMap_prod hu.ne' (x,y)
  have hp' := radialColumnMap_prod hu.ne' (x',y')
  rw [he] at hs hp
  have heS : x+y=x'+y' := hs.symm.trans hs'
  have heP : x*y=x'*y' := hp.symm.trans hp'
  have hroots : (x-x')*(x-y')=0 := by nlinarith [mul_eq_mul_left_iff.mpr (Or.inl heS : x+y=x'+y' ∨ x=0)]
  rcases mul_eq_zero.mp hroots with h | h
  · have hxx : x=x' := sub_eq_zero.mp h
    exact Prod.ext hxx (by linarith)
  · have : x=y' := sub_eq_zero.mp h
    linarith [hy'.2]

private theorem radialColumnMap_surjOn {u : ℝ} (hu : 0 < u) :
    SurjOn (radialColumnMap u) (radialColumnDomain u) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨v,w⟩ ⟨hv,hw⟩
  change 0 < v at hv
  change 0 < w at hw
  let s := u+v+w
  let d := Real.sqrt (s^2-4*u*w)
  have huv : 0 < u*v := mul_pos hu hv
  have huw : 0 < u*w := mul_pos hu hw
  have hdisc : 0 ≤ s^2-4*u*w := by dsimp [s]; nlinarith [sq_nonneg (u-v-w)]
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = s^2-4*u*w := Real.sq_sqrt hdisc
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hds : d < s := by nlinarith
  have hdu : 2*u-s < d := by dsimp [s] at *; nlinarith
  have hud : s-2*u < d := by dsimp [s] at *; nlinarith
  refine ⟨((s+d)/2,(s-d)/2), ⟨?_,?_,?_⟩, ?_⟩
  · change u < (s+d)/2; linarith
  · change 0 < (s-d)/2; linarith
  · change (s-d)/2 < u; linarith
  · apply Prod.ext <;> dsimp [radialColumnMap]
    · apply (div_eq_iff hu.ne').mpr
      dsimp [s] at *
      nlinarith
    · apply (div_eq_iff hu.ne').mpr
      nlinarith

private theorem radialColumnMap_image {u : ℝ} (hu : 0 < u) :
    radialColumnMap u '' radialColumnDomain u = Ioi 0 ×ˢ Ioi 0 :=
  Subset.antisymm (radialColumnMap_mapsTo hu).image_subset (radialColumnMap_surjOn hu)

private theorem lintegral_radialColumnMap {u : ℝ} (hu : 0 < u)
    (H : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ p in Ioi 0 ×ˢ Ioi 0, H (u+p.1+p.2) (u*p.2)) =
      ∫⁻ p in radialColumnDomain u,
        ENNReal.ofReal ((p.1-p.2)/u) * H (p.1+p.2) (p.1*p.2) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ℝ × ℝ))
    (measurableSet_Ioi.prod measurableSet_Ioo : MeasurableSet (radialColumnDomain u))
    (fun p _ => (hasFDerivAt_radialColumnMap u p).hasFDerivWithinAt)
    (radialColumnMap_injOn hu) (fun p => H (u+p.1+p.2) (u*p.2))
  change (∫⁻ x in radialColumnMap u '' radialColumnDomain u,
    H (u+x.1+x.2) (u*x.2)) = _ at h
  rw [radialColumnMap_image hu] at h
  rw [h]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  dsimp only
  rw [det_radialColumnDerivative hu.ne',
    abs_of_pos (div_pos (sub_pos.mpr (hy.2.trans hx)) hu),
    radialColumnMap_sum hu.ne', radialColumnMap_prod hu.ne']

/-- The exact column-to-ordered-eigenvalue integral. There is no hidden factor
of two here: the ordered chamber has x>y>0. -/
private theorem lintegral_column_eq_ordered
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal u *
      ∫⁻ p in Ioi 0 ×ˢ Ioi 0, H (u+p.1+p.2) (u*p.2)) =
      ∫⁻ p in radialOrderedChamber,
        ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2) := by
  let G := fun p : ℝ × ℝ => ENNReal.ofReal (p.1-p.2) * H (p.1+p.2) (p.1*p.2)
  have hG : Measurable G := (measurable_fst.sub measurable_snd).ennreal_ofReal.mul
    (hH.comp ((measurable_fst.add measurable_snd).prodMk
      (measurable_fst.mul measurable_snd)))
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), ∫⁻ p in radialColumnDomain u, G p := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [lintegral_radialColumnMap hu,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      dsimp only [G]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hu.le]
      congr 2
      exact mul_div_cancel₀ _ hu.ne'
    _ = ∫⁻ p in radialOrderedChamber, ENNReal.ofReal (p.1-p.2) * G p :=
      lintegral_interlacing G hG
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_radialOrderedChamber
      intro p hp
      dsimp only [G]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2.le), sq]
end CVQKD.Operator
end

/-! Focused real eigenvalue coordinates for the complex two-column Gram integral.
The input u is the squared norm of the nonzero first column. The ordered
eigenvalues x>u>y>0 map to the two positive squared column coordinates. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
open CVQKD
open CVQKD.Operator

theorem solution
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal u *
      ∫⁻ p in Ioi 0 ×ˢ Ioi 0, H (u+p.1+p.2) (u*p.2)) =
      (2:ℝ≥0∞)⁻¹ * ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0,
        ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2) := by
  rw [lintegral_column_eq_ordered H hH,
    lintegral_radial_quadrant_eq_twice_ordered H hH, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞), one_mul]
