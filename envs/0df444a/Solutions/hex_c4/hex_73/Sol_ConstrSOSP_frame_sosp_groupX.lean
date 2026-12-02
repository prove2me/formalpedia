-- Prove2me | solution 1 for ConstrSOSP.frame_sosp_groupX
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T15:02:13.675051+00:00
-- url     : https://prove2.me/submissions/24782c9b-8596-4d9c-8c43-128f812cb96a

import Theorems.hex_f6.hex_d2.Thm_ConstrSOSP_groupX_localisation
import Mathlib
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_b8.hex_d0.Def_ConstrSOSP_gridN
import Definitions.hex_30.hex_74.Def_ConstrSOSP_Fnorm
import Definitions.hex_2f.hex_fe.Def_ConstrSOSP_epsF
import Definitions.hex_1d.hex_61.Def_ConstrSOSP_sqrtEpsF
import Definitions.hex_06.hex_b8.Def_ConstrSOSP_boxA
import Definitions.hex_d5.hex_07.Def_ConstrSOSP_boxB
import Definitions.hex_c9.hex_5b.Def_ConstrSOSP_IsSOSP2
import Definitions.hex_73.hex_76.Def_ConstrSOSP_gradVec
import Definitions.hex_cd.hex_db.Def_ConstrSOSP_hessMat
import Definitions.hex_22.hex_7f.Def_ConstrSOSP_Dir
import Definitions.hex_08.hex_09.Def_ConstrSOSP_groupPoly
import Definitions.hex_35.hex_f0.Def_ConstrSOSP_GradCrit
import Definitions.hex_cb.hex_2f.Def_ConstrSOSP_eps0
import Definitions.hex_8d.hex_25.Def_ConstrSOSP_fFrame
import Definitions.hex_e9.hex_da.Def_ConstrSOSP_fGrid
import Definitions.hex_14.hex_7a.Def_ConstrSOSP_cellInterp
import Definitions.hex_ba.hex_60.Def_ConstrSOSP_Circuit_app
import Definitions.hex_c5.hex_23.Def_ConstrSOSP_frameM
import Definitions.hex_aa.hex_cf.Def_ConstrSOSP_frameS
import Definitions.hex_1d.hex_47.Def_ConstrSOSP_IsSOSP
import Definitions.hex_86.hex_6b.Def_ConstrSOSP_InGroupXCell

open ConstrSOSP

namespace GroupGrad

noncomputable def h (t : ℝ) := 6*t^5 - 15*t^4 + 10*t^3
noncomputable def w0 (t : ℝ) := t - 6*t^3 + 8*t^4 - 3*t^5
noncomputable def w1 (t : ℝ) := -4*t^3 + 7*t^4 - 3*t^5
noncomputable def mix (t u v : ℝ) := (1-h t)*u + h t*v
noncomputable def slope (σ t Δ g0 g1 : ℝ) :=
  (30*t^2*(1-t)^2)*Δ + (1-18*t^2+32*t^3-15*t^4)*g0 +
    (-12*t^2+28*t^3-15*t^4)*g1 + σ*t*(1-t)*(1-2*t)

noncomputable def gx (σ c d a b : ℝ) (D00 D10 D01 D11 : Dir) (x y : ℝ) :=
  slope σ x (mix y (d-c) (b-a) + w0 y*(dirGrad D10 1-dirGrad D00 1) +
    w1 y*(dirGrad D11 1-dirGrad D01 1))
    (mix y (dirGrad D00 0) (dirGrad D01 0)) (mix y (dirGrad D10 0) (dirGrad D11 0))

noncomputable def gy (σ c d a b : ℝ) (D00 D10 D01 D11 : Dir) (x y : ℝ) :=
  slope σ y (mix x (a-c) (b-d) + w0 x*(dirGrad D01 0-dirGrad D00 0) +
    w1 x*(dirGrad D11 0-dirGrad D10 0))
    (mix x (dirGrad D00 1) (dirGrad D10 1)) (mix x (dirGrad D01 1) (dirGrad D11 1))

open Polynomial

private noncomputable def sliceP (v Δ g0 g1 σ : ℝ) : Polynomial ℝ :=
  monomial 0 v + monomial 1 g0 + monomial 2 (σ/2) +
  monomial 3 (10*Δ-6*g0-4*g1-σ) + monomial 4 (-15*Δ+8*g0+7*g1+σ/2) +
  monomial 5 (6*Δ-3*g0-3*g1)

private theorem slice_deriv (v Δ g0 g1 σ t : ℝ) :
    deriv (fun s => (sliceP v Δ g0 g1 σ).eval s) t = slope σ t Δ g0 g1 := by
  rw [Polynomial.deriv]
  norm_num [sliceP, derivative_monomial, eval_monomial, slope]
  ring
end GroupGrad
open Polynomial

namespace GroupGrad
set_option maxHeartbeats 2000000 in
theorem partials (σ c d a b : ℝ) (D00 D10 D01 D11 : Dir) (x y : ℝ) :
    deriv (fun s => groupPoly σ c d a b D00 D10 D01 D11 s y) x = gx σ c d a b D00 D10 D01 D11 x y ∧
    deriv (fun s => groupPoly σ c d a b D00 D10 D01 D11 x s) y = gy σ c d a b D00 D10 D01 D11 x y := by
  let f := groupPoly σ c d a b D00 D10 D01 D11
  let vx := mix y c a + w0 y * dirGrad D00 1 + w1 y * dirGrad D01 1 +
    σ/2 * (y^2*(1-y)^2)
  let vy := mix x c d + w0 x * dirGrad D00 0 + w1 x * dirGrad D10 0 +
    σ/2 * (x^2*(1-x)^2)
  let Δx := mix y (d-c) (b-a) + w0 y*(dirGrad D10 1-dirGrad D00 1) +
    w1 y*(dirGrad D11 1-dirGrad D01 1)
  let Δy := mix x (a-c) (b-d) + w0 x*(dirGrad D01 0-dirGrad D00 0) +
    w1 x*(dirGrad D11 0-dirGrad D10 0)
  have ex : (fun s => f s y) = fun s => (sliceP vx Δx
      (mix y (dirGrad D00 0) (dirGrad D01 0)) (mix y (dirGrad D10 0) (dirGrad D11 0)) σ).eval s := by
    funext s
    simp [f, groupPoly, fsigma, Fin.sum_univ_two, vx, Δx, mix, h, w0, w1, sliceP, eval_monomial]
    ring
  have ey : (fun s => f x s) = fun s => (sliceP vy Δy
      (mix x (dirGrad D00 1) (dirGrad D10 1)) (mix x (dirGrad D01 1) (dirGrad D11 1)) σ).eval s := by
    funext s
    simp [f, groupPoly, fsigma, Fin.sum_univ_two, vy, Δy, mix, h, w0, w1, sliceP, eval_monomial]
    ring
  change deriv (fun s => f s y) x = _ ∧ deriv (fun s => f x s) y = _
  rw [ex, ey, slice_deriv, slice_deriv]
  exact ⟨rfl,rfl⟩
end GroupGrad


namespace ConstrSOSP
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem stdCert11loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    0 < 15 * x ^ 4 - 29 * x ^ 3 + (27 / 2) * x ^ 2 + (1 / 2) * x + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 15 * x ^ 4 - 29 * x ^ 3 + (27 / 2) * x ^ 2 + (1 / 2) * x + (4999999999 / 10000000000) = (3749999999 / 10000000000) + (
        (1 - x) ^ 4 * (1) +
        (x - 0) * (1 - x) ^ 3 * (8) +
        (x - 0) ^ 2 * (1 - x) ^ 2 * (126) +
        (x - 0) ^ 4 * (1)) / 8 by ring]
  positivity


theorem stdCert11lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (-1 / 2) 1 0 1 0 Dir.right Dir.right Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (-1 / 2) 1 0 1 0 Dir.right Dir.right Dir.right Dir.right x y) - (eps0 : ℝ) = 15 * x ^ 4 - 29 * x ^ 3 + (27 / 2) * x ^ 2 + (1 / 2) * x + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring]
  exact stdCert11loPoly x y hxl hxu hyl hyu


private theorem stdCert21loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    0 < -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ ((3 / 4) - y) := sub_nonneg.mpr hyu
  rw [show -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) = (4999999999 / 10000000000) + (
        (1 - x) ^ 5 * (64 * (y - 0) * ((3 / 4) - y) ^ 3 + 2064 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 840 * (y - 0) ^ 3 * ((3 / 4) - y) + 55 * (y - 0) ^ 4) +
        (x - 0) * (1 - x) ^ 4 * (320 * (y - 0) * ((3 / 4) - y) ^ 3 + 11760 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 4920 * (y - 0) ^ 3 * ((3 / 4) - y) + 365 * (y - 0) ^ 4) +
        (x - 0) ^ 2 * (1 - x) ^ 3 * (640 * (y - 0) * ((3 / 4) - y) ^ 3 + 26400 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 11280 * (y - 0) ^ 3 * ((3 / 4) - y) + 910 * (y - 0) ^ 4) +
        (x - 0) ^ 3 * (1 - x) ^ 2 * (640 * (y - 0) * ((3 / 4) - y) ^ 3 + 14880 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 5520 * (y - 0) ^ 3 * ((3 / 4) - y) + 190 * (y - 0) ^ 4) +
        (x - 0) ^ 4 * (1 - x) * (320 * (y - 0) * ((3 / 4) - y) ^ 3 + 8880 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 3480 * (y - 0) ^ 3 * ((3 / 4) - y) + 185 * (y - 0) ^ 4) +
        (x - 0) ^ 5 * (64 * (y - 0) * ((3 / 4) - y) ^ 3 + 2064 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 840 * (y - 0) ^ 3 * ((3 / 4) - y) + 55 * (y - 0) ^ 4)) / 54 by ring]
  positivity


theorem stdCert21lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    (eps0 : ℝ) < -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.right x y) - (eps0 : ℝ) = -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring]
  exact stdCert21loPoly x y hxl hxu hyl hyu


private theorem stdCert22loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    0 < 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - (3 / 4)) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) = (1616210937 / 5000000000) + (
        (1 - x) ^ 4 * (128 * (1 - y) ^ 5 + 775 * (y - (3 / 4)) * (1 - y) ^ 4 + 1730 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 1810 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 905 * (y - (3 / 4)) ^ 4 * (1 - y) + 181 * (y - (3 / 4)) ^ 5) +
        (x - 0) * (1 - x) ^ 3 * (1024 * (1 - y) ^ 5 + 5660 * (y - (3 / 4)) * (1 - y) ^ 4 + 12040 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 12360 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 6180 * (y - (3 / 4)) ^ 4 * (1 - y) + 1236 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 2 * (1 - x) ^ 2 * (11358 * (1 - y) ^ 5 + 69750 * (y - (3 / 4)) * (1 - y) ^ 4 + 156780 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 164460 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 82230 * (y - (3 / 4)) ^ 4 * (1 - y) + 16446 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 3 * (1 - x) * (540 * (y - (3 / 4)) * (1 - y) ^ 4 + 1800 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 2120 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 1060 * (y - (3 / 4)) ^ 4 * (1 - y) + 212 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 4 * (128 * (1 - y) ^ 5 + 775 * (y - (3 / 4)) * (1 - y) ^ 4 + 1730 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 1810 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 905 * (y - (3 / 4)) ^ 4 * (1 - y) + 181 * (y - (3 / 4)) ^ 5)) / 1 by ring]
  positivity


theorem stdCert22lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (-1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (-1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.right x y) - (eps0 : ℝ) = 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring]
  exact stdCert22loPoly x y hxl hxu hyl hyu



end ConstrSOSP

open GroupGrad

namespace FrameSlope
open ConstrSOSP

private theorem h_nonneg (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ h t := by
  have hu' : 0 ≤ 1 - t := sub_nonneg.mpr hu
  rw [show h t = 10*t^3*(1-t)^2 + 5*t^4*(1-t) + t^5 by unfold h; ring]
  positivity

private theorem mix_mono {t u v U V : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hu : u ≤ U) (hv : v ≤ V) : mix t u v ≤ mix t U V := by
  have hw : 0 ≤ h t := h_nonneg t ht.1 ht.2
  have hw' : 0 ≤ 1 - h t := by
    rw [show 1 - h t = h (1-t) by unfold h; ring]
    exact h_nonneg _ (by linarith [ht.2]) (by linarith [ht.1])
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left hu hw') (mul_le_mul_of_nonneg_left hv hw)

private theorem slope_mono {σ t Δ Δ' g0 g1 : ℝ} (hΔ : Δ ≤ Δ') :
    GroupGrad.slope σ t Δ g0 g1 ≤ GroupGrad.slope σ t Δ' g0 g1 := by
  unfold GroupGrad.slope
  gcongr

private theorem horizontal {a b c d l₀ l₁ x y : ℝ} {d₁ d₂ d₃ d₄ : Dir}
    (hy : 0 ≤ y ∧ y ≤ 1) (h₀ : l₀ ≤ c-d) (h₁ : l₁ ≤ a-b)
    (lo : (eps0 : ℝ) < -gx (-1/2) l₀ 0 l₁ 0 d₁ d₂ d₃ d₄ x y) :
    (eps0 : ℝ) < -gx (-1/2) c d a b d₁ d₂ d₃ d₄ x y := by
  apply lt_of_lt_of_le lo
  apply neg_le_neg
  unfold gx
  apply slope_mono
  apply add_le_add_left
  apply add_le_add_left
  exact mix_mono hy (by linarith) (by linarith)

private theorem vertical {a b c d x y : ℝ} {d₁ d₂ d₃ d₄ : Dir}
    (hx : 0 ≤ x ∧ x ≤ 1) (h₀ : 1 ≤ c-a) (h₁ : 1 ≤ d-b)
    (lo : (eps0 : ℝ) < -gy (-1/2) 1 1 0 0 d₁ d₂ d₃ d₄ x y) :
    (eps0 : ℝ) < -gy (-1/2) c d a b d₁ d₂ d₃ d₄ x y := by
  apply lt_of_lt_of_le lo
  apply neg_le_neg
  unfold gy
  apply slope_mono
  apply add_le_add_left
  apply add_le_add_left
  exact mix_mono hx (by linarith) (by linarith)

theorem right {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h₀ : 1 ≤ c-d) (h₁ : 1 ≤ a-b) :
    (eps0 : ℝ) < -gx (-1/2) c d a b .right .right .right .right x y :=
  horizontal hy h₀ h₁ (stdCert11lo x y hx.1 hx.2 hy.1 hy.2)

private theorem turn {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h₀ : -1 ≤ c-d) (h₁ : 1 ≤ a-b) (h₂ : 1 ≤ c-a) (h₃ : 1 ≤ d-b) :
    (eps0 : ℝ) < -gx (-1/2) c d a b .up .up .right .right x y ∨
    (eps0 : ℝ) < -gy (-1/2) c d a b .up .up .right .right x y := by
  rcases le_total y (3/4) with hB | hT
  · exact Or.inr (vertical hx h₂ h₃ (stdCert21lo x y hx.1 hx.2 hy.1 hB))
  · exact Or.inl (horizontal hy h₀ h₁ (stdCert22lo x y hx.1 hx.2 hT hy.2))

private theorem complement {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : 0 ≤ 1-x ∧ 1-x ≤ 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem left {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h0 : 1 ≤ d-c) (h1 : 1 ≤ b-a) :
    (eps0 : ℝ) < gx (-1/2) c d a b .left .left .left .left x y := by
  have hc := right (c := d) (d := c) (a := b) (b := a) (complement hx) hy h0 h1
  have he0 : -gx (-1/2) d c b a .right .right .right .right (1-x) y = gx (-1/2) c d a b .left .left .left .left x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rwa [he0] at hc

theorem up {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h0 : 1 ≤ c-a) (h1 : 1 ≤ d-b) :
    (eps0 : ℝ) < -gy (-1/2) c d a b .up .up .up .up x y := by
  have hc := right (c := c) (d := a) (a := d) (b := b) hy hx h0 h1
  have he0 : -gx (-1/2) c a d b .right .right .right .right y x = -gy (-1/2) c d a b .up .up .up .up x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rwa [he0] at hc

theorem down {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h0 : 1 ≤ a-c) (h1 : 1 ≤ b-d) :
    (eps0 : ℝ) < gy (-1/2) c d a b .down .down .down .down x y := by
  have hc := right (c := a) (d := c) (a := b) (b := d) (complement hy) hx h0 h1
  have he0 : -gx (-1/2) a c b d .right .right .right .right (1-y) x = gy (-1/2) c d a b .down .down .down .down x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rwa [he0] at hc

theorem belowTurn {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h0 : -1 ≤ c-a) (h1 : 1 ≤ d-b) (h2 : 1 ≤ c-d) (h3 : 1 ≤ a-b) :
    (eps0 : ℝ) < -gy (-1/2) c d a b .right .up .right .up x y ∨
    (eps0 : ℝ) < -gx (-1/2) c d a b .right .up .right .up x y := by
  have hc := turn (c := c) (d := a) (a := d) (b := b) hy hx h0 h1 h2 h3
  have he0 : -gx (-1/2) c a d b .up .up .right .right y x = -gy (-1/2) c d a b .right .up .right .up x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have he1 : -gy (-1/2) c a d b .up .up .right .right y x = -gx (-1/2) c d a b .right .up .right .up x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rwa [he0, he1] at hc

theorem aboveTurn {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h0 : -1 ≤ a-c) (h1 : 1 ≤ b-d) (h2 : 1 ≤ a-b) (h3 : 1 ≤ c-d) :
    (eps0 : ℝ) < gy (-1/2) c d a b .right .down .right .down x y ∨
    (eps0 : ℝ) < -gx (-1/2) c d a b .right .down .right .down x y := by
  have hc := turn (c := a) (d := c) (a := b) (b := d) (complement hy) hx h0 h1 h2 h3
  have he0 : -gx (-1/2) a c b d .up .up .right .right (1-y) x = gy (-1/2) c d a b .right .down .right .down x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have he1 : -gy (-1/2) a c b d .up .up .right .right (1-y) x = -gx (-1/2) c d a b .right .down .right .down x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rwa [he0, he1] at hc

theorem rightLowerTurn {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h0 : -1 ≤ d-c) (h1 : 1 ≤ b-a) (h2 : 1 ≤ d-b) (h3 : 1 ≤ c-a) :
    (eps0 : ℝ) < gx (-1/2) c d a b .up .up .left .left x y ∨
    (eps0 : ℝ) < -gy (-1/2) c d a b .up .up .left .left x y := by
  have hc := turn (c := d) (d := c) (a := b) (b := a) (complement hx) hy h0 h1 h2 h3
  have he0 : -gx (-1/2) d c b a .up .up .right .right (1-x) y = gx (-1/2) c d a b .up .up .left .left x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have he1 : -gy (-1/2) d c b a .up .up .right .right (1-x) y = -gy (-1/2) c d a b .up .up .left .left x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rwa [he0, he1] at hc

theorem rightUpperTurn {c d a b x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h0 : -1 ≤ b-a) (h1 : 1 ≤ d-c) (h2 : 1 ≤ b-d) (h3 : 1 ≤ a-c) :
    (eps0 : ℝ) < gx (-1/2) c d a b .left .left .down .down x y ∨
    (eps0 : ℝ) < gy (-1/2) c d a b .left .left .down .down x y := by
  have hc := turn (c := b) (d := a) (a := d) (b := c) (complement hx) (complement hy) h0 h1 h2 h3
  have he0 : -gx (-1/2) b a d c .up .up .right .right (1-x) (1-y) = gx (-1/2) c d a b .left .left .down .down x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have he1 : -gy (-1/2) b a d c .up .up .right .right (1-x) (1-y) = gy (-1/2) c d a b .left .left .down .down x y := by
    norm_num [gx, gy, GroupGrad.slope, mix, h, w0, w1, dirGrad, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rwa [he0, he1] at hc

end FrameSlope

namespace GridEdge
open ConstrSOSP
private abbrev E := Fin 2 → ℝ

noncomputable def patch (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) : ℝ :=
  fsigma (-1 / 2) (fun i j => val (a + (i : ℕ)) (b + (j : ℕ)))
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 0)
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 1) (p 0 - a) (p 1 - b)

theorem patch_smooth (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ) (a b : ℤ) :
    ContDiff ℝ 2 (patch val grad a b) := by
  unfold patch fsigma
  simp only [Fin.sum_univ_two, if_true, Fin.isValue, one_ne_zero, if_false]
  fun_prop

private def match₂ (f g : E → ℝ) (p : E) : Prop :=
  f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
    fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p

private theorem smooth_der {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private theorem vanish {f n r : E → ℝ} (hf : ContDiff ℝ 2 f) (hn : ContDiff ℝ 2 n)
    (hr : ContDiff ℝ 2 r) (p : E) (hp : n p = 0) :
    match₂ (fun t => f t + n t ^ 3 * r t) f p := by
  let A := fun t => n t * n t
  let B := fun t => n t * r t
  have hA : ContDiff ℝ 2 A := hn.mul hn
  have hB : ContDiff ℝ 2 B := hn.mul hr
  have da := hA.differentiable (by norm_num)
  have db := hB.differentiable (by norm_num)
  have df := hf.differentiable (by norm_num)
  have ha : A p = 0 := by simp [A, hp]
  have hb : B p = 0 := by simp [B, hp]
  have had : fderiv ℝ A p = 0 := by
    have dn := hn.differentiable (by norm_num) p
    simp [A, fderiv_fun_mul dn dn, hp]
  have eqf : (fun t => f t + n t ^ 3 * r t) = fun t => f t + A t * B t := by
    funext t
    dsimp [A, B]
    ring
  rw [eqf]
  have eqd : fderiv ℝ (fun t => f t + A t * B t) = fun t =>
      fderiv ℝ f t + (A t • fderiv ℝ B t + B t • fderiv ℝ A t) := by
    funext t
    change fderiv ℝ (f + A * B) t = _
    rw [fderiv_add (df t) ((da t).mul (db t)), fderiv_mul (da t) (db t)]
  unfold match₂
  rw [eqd]
  refine ⟨by simp [ha], by simp [ha, hb], ?_⟩
  have dA := smooth_der hA
  have dB := smooth_der hB
  change fderiv ℝ (fderiv ℝ f + (A • fderiv ℝ B + B • fderiv ℝ A)) p = _
  rw [fderiv_add (smooth_der hf p) (((da p).smul (dB p)).add ((db p).smul (dA p))),
    fderiv_add ((da p).smul (dB p)) ((db p).smul (dA p)),
    fderiv_smul (da p) (dB p), fderiv_smul (db p) (dA p)]
  simp [ha, hb, had]

private noncomputable def tailH (u v g h s x : ℝ) : ℝ :=
  10*(v-u)-6*g-4*h-s + x*(-15*(v-u)+8*g+7*h+s/2) + x^2*(6*(v-u)-3*g-3*h)

private noncomputable def H (u v g h s x : ℝ) : ℝ :=
  u + g*x + s/2*x^2 + x^3*tailH u v g h s x

private theorem reverseH (u v g h s x : ℝ) :
    H u v g h s (x+1) = H v u (-h) (-g) s (-x) := by
  unfold H tailH
  ring

private theorem hermiteGlue (u v w g h k n : E → ℝ) (s : ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hk : ContDiff ℝ 2 k)
    (hn : ContDiff ℝ 2 n) (p : E) (hp : n p = 0) :
    match₂ (fun t => H (u t) (v t) (g t) (h t) s (n t+1))
      (fun t => H (v t) (w t) (h t) (k t) s (n t)) p := by
  let f := fun t => v t + h t*n t + s/2*n t^2
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  let l := fun t => -tailH (v t) (u t) (-h t) (-g t) s (-n t)
  let r := fun t => tailH (v t) (w t) (h t) (k t) s (n t)
  have hl : ContDiff ℝ 2 l := by dsimp [l, tailH]; fun_prop
  have hr : ContDiff ℝ 2 r := by dsimp [r, tailH]; fun_prop
  have left : (fun t => H (u t) (v t) (g t) (h t) s (n t+1)) =
      fun t => f t + n t^3*l t := by
    funext t
    rw [reverseH]
    dsimp [H, f, l]
    ring
  rw [left]
  obtain ⟨a,b,c⟩ := vanish hf hn hl p hp
  obtain ⟨d,e,q⟩ := vanish hf hn hr p hp
  exact ⟨a.trans d.symm, b.trans e.symm, c.trans q.symm⟩

private noncomputable def basis (t : ℝ) := 6*t^5-15*t^4+10*t^3
private noncomputable def wl (t : ℝ) := t-6*t^3+8*t^4-3*t^5
private noncomputable def wr (t : ℝ) := -4*t^3+7*t^4-3*t^5
private noncomputable def quad (t : ℝ) := t^2*(1-t)^2

private theorem foldBasis (t : ℝ) : 6*t^5-15*t^4+10*t^3 = basis t := rfl
private theorem foldWl (t : ℝ) : t-6*t^3+8*t^4-3*t^5 = wl t := rfl
private theorem foldWr (t : ℝ) : -4*t^3+7*t^4-3*t^5 = wr t := rfl
private theorem foldQuad (t : ℝ) : t^2*(1-t)^2 = quad t := rfl

private theorem Hform (u v g h s x : ℝ) : H u v g h s x =
    u*(1-basis x)+v*basis x+g*wl x+h*wr x+s/2*quad x := by
  unfold H tailH basis wl wr quad
  ring

private theorem verticalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 0 1) (η 0 0) (η 0 1) s y)
      (H (z 1 0) (z 1 1) (η 1 0) (η 1 1) s y)
      (H (ξ 0 0) (ξ 0 1) 0 0 0 y)
      (H (ξ 1 0) (ξ 1 1) 0 0 0 y) s x := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem horizontalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 1 0) (ξ 0 0) (ξ 1 0) s x)
      (H (z 0 1) (z 1 1) (ξ 0 1) (ξ 1 1) s x)
      (H (η 0 0) (η 1 0) 0 0 0 x)
      (H (η 0 1) (η 1 1) 0 0 0 x) s y := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem Hsmooth (u v g h s : ℝ) (t : E → ℝ) (ht : ContDiff ℝ 2 t) :
    ContDiff ℝ 2 (fun p => H u v g h s (t p)) := by
  unfold H tailH
  fun_prop

theorem vertical (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 0 = ((a+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad (a+1) b) p := by
  let t := fun q : E => q 1 - (b : ℝ)
  let n := fun q : E => q 0 - ((a+1 : ℤ) : ℝ)
  let V := fun (i : ℤ) (q : E) =>
    H (val i b) (val i (b+1)) (grad i b 1) (grad i (b+1) 1) (-1/2) (t q)
  let G := fun (i : ℤ) (q : E) =>
    H (grad i b 0) (grad i (b+1) 0) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (i : ℤ) : patch val grad i b = fun q =>
      H (V i q) (V (i+1) q) (G i q) (G (i+1) q) (-1/2) (q 0 - i) := by
    funext q
    unfold patch
    rw [verticalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 0 - (a : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

theorem horizontal (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 1 = ((b+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad a (b+1)) p := by
  let t := fun q : E => q 0 - (a : ℝ)
  let n := fun q : E => q 1 - ((b+1 : ℤ) : ℝ)
  let V := fun (j : ℤ) (q : E) =>
    H (val a j) (val (a+1) j) (grad a j 0) (grad (a+1) j 0) (-1/2) (t q)
  let G := fun (j : ℤ) (q : E) =>
    H (grad a j 1) (grad (a+1) j 1) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (j : ℤ) : patch val grad a j = fun q =>
      H (V j q) (V (j+1) q) (G j q) (G (j+1) q) (-1/2) (q 1 - j) := by
    funext q
    unfold patch
    rw [horizontalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 1 - (b : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

end GridEdge

open Filter Topology

namespace ConstrSOSP

private noncomputable def gridCellIdx (lo hi : ℤ) (x : ℝ) : ℤ :=
  max lo (min (hi - 1) ⌊x⌋)

private theorem gridCellIdx_eventually (lo hi : ℤ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, gridCellIdx lo hi y = gridCellIdx lo hi x ∨
      (gridCellIdx lo hi y + 1 = gridCellIdx lo hi x ∧
        x = (gridCellIdx lo hi x : ℝ)) := by
  have hupper := gt_mem_nhds (Int.lt_floor_add_one x)
  rcases (Int.floor_le x).eq_or_lt with heq | hlt
  · have hbelow : (⌊x⌋ : ℝ) - 1 < x := by linarith
    filter_upwards [lt_mem_nhds hbelow, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ - 1 ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hy₁.le)
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    unfold gridCellIdx
    by_cases h : max lo (min (hi - 1) ⌊y⌋) = max lo (min (hi - 1) ⌊x⌋)
    · exact Or.inl h
    · have hx : max lo (min (hi - 1) ⌊x⌋) = ⌊x⌋ := by omega
      exact Or.inr ⟨by omega, by rw [hx]; exact heq.symm⟩
  · filter_upwards [lt_mem_nhds hlt, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ ≤ ⌊y⌋ := Int.le_floor.mpr hy₁.le
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    exact Or.inl (by simp [gridCellIdx, h₂.antisymm h₁])

private theorem gridCellIdx_eventually_plane (lo hi : ℤ) (p : Fin 2 → ℝ) :
    ∀ᶠ z in 𝓝 p, ∀ i, gridCellIdx lo hi (z i) = gridCellIdx lo hi (p i) ∨
      (gridCellIdx lo hi (z i) + 1 = gridCellIdx lo hi (p i) ∧
        p i = (gridCellIdx lo hi (p i) : ℝ)) := by
  apply Filter.eventually_all.mpr
  intro i
  exact (continuous_apply i).continuousAt (gridCellIdx_eventually lo hi (p i))

end ConstrSOSP

namespace ConstrSOSP
open Filter
open scoped Topology

section

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem grid_hasFDerivAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (D : E →L[ℝ] F) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hd : ∀ i ∈ I, HasFDerivAt (patch i) D x) :
    HasFDerivAt (fun y => patch (tag y) y) D x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I,
      ‖patch i y - patch i x - D (y - x)‖ ≤ c * ‖y - x‖ :=
    (eventually_all_finset I).2 fun i hi => Asymptotics.isLittleO_iff.mp (hd i hi).isLittleO hc
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem grid_continuousAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hcont : ∀ i ∈ I, ContinuousAt (patch i) x) :
    ContinuousAt (fun y => patch (tag y) y) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, dist (patch i y) (patch i x) < ε :=
    (eventually_all_finset I).2 fun i hi => Metric.tendsto_nhds.mp (hcont i hi) ε hε
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

theorem grid_contDiff_two_of_pieces (tag : E → ι) (patch : ι → E → F)
    (hs : ∀ i, ContDiff ℝ 2 (patch i))
    (hglue : ∀ x, ∃ I : Finset ι, (∀ᶠ y in 𝓝 x, tag y ∈ I) ∧ ∀ i ∈ I,
      patch i x = patch (tag x) x ∧
      fderiv ℝ (patch i) x = fderiv ℝ (patch (tag x)) x ∧
      fderiv ℝ (fderiv ℝ (patch i)) x = fderiv ℝ (fderiv ℝ (patch (tag x))) x) :
    ContDiff ℝ 2 (fun x => patch (tag x) x) := by
  let D := fun i => fderiv ℝ (patch i)
  let H := fun i => fderiv ℝ (D i)
  have hs' (i : ι) : ContDiff ℝ 1 (D i) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp (hs i) |>.2.2
  have hf (x : E) : HasFDerivAt (fun y => patch (tag y) y) (D (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag patch x I _ hloc (fun i hi => (ha i hi).1) ?_
    intro i hi
    rw [show D (tag x) x = fderiv ℝ (patch i) x from (ha i hi).2.1.symm]
    exact ((hs i).differentiable (by norm_num) x).hasFDerivAt
  have hd (x : E) : HasFDerivAt (fun y => D (tag y) y) (H (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag D x I _ hloc (fun i hi => (ha i hi).2.1) ?_
    intro i hi
    rw [show H (tag x) x = fderiv ℝ (D i) x from (ha i hi).2.2.symm]
    exact ((hs' i).differentiable (by norm_num) x).hasFDerivAt
  have hH : Continuous (fun y => H (tag y) y) := by
    apply continuous_iff_continuousAt.2
    intro x
    obtain ⟨I, hloc, ha⟩ := hglue x
    exact grid_continuousAt_of_pieces tag H x I hloc (fun i hi => (ha i hi).2.2)
      (fun i _ => ((hs' i).continuous_fderiv (by norm_num)).continuousAt)
  refine (contDiff_succ_iff_fderiv (n := 1)).2
    ⟨fun x => (hf x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x => patch (tag x) x) = (fun x => D (tag x) x) from
    funext fun x => (hf x).fderiv]
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
  rwa [show fderiv ℝ (fun x => D (tag x) x) = (fun x => H (tag x) x) from
    funext fun x => (hd x).fderiv]

end
end ConstrSOSP

open Filter
open scoped Topology

namespace GridJoin

private abbrev Plane := Fin 2 → ℝ

private noncomputable def jet (p : Plane) (f : Plane → ℝ) :=
  (f p, fderiv ℝ f p, fderiv ℝ (fderiv ℝ f) p)

private theorem jet_eq {p : Plane} {f g : Plane → ℝ} :
    jet p f = jet p g ↔ f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
      fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p := by
  simp [jet]

private noncomputable def sides (k : ℤ) (t : ℝ) : Finset ℤ :=
  insert k (if t = (k : ℝ) then {k - 1} else ∅)

private theorem mem_sides {k n : ℤ} {t : ℝ} :
    n ∈ sides k t ↔ n = k ∨ (n + 1 = k ∧ t = (k : ℝ)) := by
  have pred_eq : n = k - 1 ↔ n + 1 = k := by omega
  by_cases ht : t = (k : ℝ) <;> simp [sides, ht, pred_eq]

private theorem local_tags
    (idx : ℝ → ℤ)
    (hi : ∀ t : ℝ, ∀ᶠ u in 𝓝 t, idx u = idx t ∨ (idx u + 1 = idx t ∧ t = (idx t : ℝ)))
    (patch : ℤ → ℤ → Plane → ℝ)
    (hvert : ∀ a b p, p 0 = ((a+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch (a+1) b))
    (hhoriz : ∀ a b p, p 1 = ((b+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch a (b+1)))
    (p : Plane) :
    ∃ I : Finset (ℤ × ℤ), (∀ᶠ y in 𝓝 p, (idx (y 0), idx (y 1)) ∈ I) ∧
      ∀ i ∈ I, jet p (patch i.1 i.2) = jet p (patch (idx (p 0)) (idx (p 1))) := by
  let a := idx (p 0)
  let b := idx (p 1)
  refine ⟨(sides a (p 0)).product (sides b (p 1)), ?_, ?_⟩
  · have h0 := (continuous_apply (0 : Fin 2)).continuousAt (x := p)
    have h1 := (continuous_apply (1 : Fin 2)).continuousAt (x := p)
    filter_upwards [h0 (hi (p 0)), h1 (hi (p 1))] with y hy0 hy1
    exact Finset.mem_product.mpr ⟨mem_sides.mpr hy0, mem_sides.mpr hy1⟩
  · rintro ⟨k,l⟩ h
    obtain ⟨hk, hl⟩ := Finset.mem_product.mp h
    change k ∈ sides a (p 0) at hk
    change l ∈ sides b (p 1) at hl
    change jet p (patch k l) = jet p (patch a b)
    calc
      _ = jet p (patch a l) := by
        rcases mem_sides.mp hk with e | ⟨e, hx⟩
        · rw [e]
        · change k + 1 = a at e
          change p 0 = (a : ℝ) at hx
          rw [← e] at hx ⊢
          exact hvert k l p hx
      _ = _ := by
        rcases mem_sides.mp hl with e | ⟨e, hy⟩
        · rw [e]
        · change l + 1 = b at e
          change p 1 = (b : ℝ) at hy
          rw [← e] at hy ⊢
          exact hhoriz a l p hy

end GridJoin

open ConstrSOSP

private theorem smooth_cell_interp (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ) (lo hi : ℤ) :
    ContDiff ℝ 2 (cellInterp val grad lo hi) := by
  let idx := gridCellIdx lo hi
  let patch := GridEdge.patch val grad
  let tag := fun p : Fin 2 → ℝ => (idx (p 0), idx (p 1))
  change ContDiff ℝ 2 (fun p => patch (tag p).1 (tag p).2 p)
  apply grid_contDiff_two_of_pieces tag (fun i => patch i.1 i.2)
  · exact fun i => GridEdge.patch_smooth val grad i.1 i.2
  · intro p
    obtain ⟨I, hI, hmatch⟩ := GridJoin.local_tags idx (gridCellIdx_eventually lo hi) patch
      (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.vertical val grad a b z hz))
      (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.horizontal val grad a b z hz)) p
    exact ⟨I, hI, fun i hi' => GridJoin.jet_eq.mp (hmatch i hi')⟩


namespace FrameCore

noncomputable abbrev idx (C : Circuit) := gridCellIdx (-(frameM C.n : ℤ)) (gridN C.n + frameM C.n)
noncomputable abbrev arrow (C : Circuit) (a b : ℤ) :=
  gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))

theorem frame_smooth (C : Circuit) : ContDiff ℝ 2 (fFrame C) :=
  smooth_cell_interp _ _ _ _

private theorem active (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → Fin 2 → ℝ) (lo hi : ℤ) (p : Fin 2 → ℝ) :
    fderiv ℝ (cellInterp V G lo hi) p =
      fderiv ℝ (GridEdge.patch V G (gridCellIdx lo hi (p 0)) (gridCellIdx lo hi (p 1))) p := by
  let idx := gridCellIdx lo hi
  let patch := GridEdge.patch V G
  let tag := fun p : Fin 2 → ℝ => (idx (p 0), idx (p 1))
  obtain ⟨I, hI, hmatch⟩ := GridJoin.local_tags idx (gridCellIdx_eventually lo hi) patch
    (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.vertical V G a b z hz))
    (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.horizontal V G a b z hz)) p
  apply HasFDerivAt.fderiv
  apply grid_hasFDerivAt_of_pieces tag (fun i => patch i.1 i.2) p I _ hI
    (fun i hi' => (GridJoin.jet_eq.mp (hmatch i hi')).1)
  intro i hi'
  rw [← (GridJoin.jet_eq.mp (hmatch i hi')).2.1]
  exact ((GridEdge.patch_smooth V G i.1 i.2).differentiable (by norm_num) p).hasFDerivAt

noncomputable abbrev loc (C : Circuit) (a b : ℤ) :=
  groupPoly (-1/2) (cornerVal C a b) (cornerVal C (a+1) b) (cornerVal C a (b+1))
    (cornerVal C (a+1) (b+1)) (arrow C a b) (arrow C (a+1) b) (arrow C a (b+1))
    (arrow C (a+1) (b+1))

private theorem patch_loc (C : Circuit) (a b : ℤ) (p : Fin 2 → ℝ) :
    GridEdge.patch (cornerVal C) (cornerGrad C) a b p = loc C a b (p 0-a) (p 1-b) := by
  unfold GridEdge.patch loc groupPoly
  congr 1 <;> funext i j <;> fin_cases i <;> fin_cases j <;> simp [cornerGrad, arrow]

private theorem axis {F : (Fin 2 → ℝ) → ℝ} (p : Fin 2 → ℝ) (i : Fin 2) (x : ℝ)
    (h : DifferentiableAt ℝ F p) :
    gradVec F p i = deriv (fun s : ℝ => F (p + (s-x) • Pi.single i 1)) x := by
  let e : Fin 2 → ℝ := Pi.single i 1
  have hline : HasDerivAt (fun s : ℝ => p + (s-x) • e) e x := by
    simpa using ((((hasDerivAt_id x).sub_const x).smul_const e).const_add p)
  have hd : HasFDerivAt F (fderiv ℝ F p) (p + (x-x) • e) := by simpa using h.hasFDerivAt
  exact (hd.comp_hasDerivAt x hline).deriv.symm

theorem slopes (C : Circuit) (p : Fin 2 → ℝ) (a b : ℤ)
    (ha : a = idx C (p 0)) (hb : b = idx C (p 1)) :
    let c := cornerVal C a b; let d := cornerVal C (a+1) b
    let v := cornerVal C a (b+1); let w := cornerVal C (a+1) (b+1)
    let d0 := arrow C a b; let d1 := arrow C (a+1) b
    let d2 := arrow C a (b+1); let d3 := arrow C (a+1) (b+1)
    gradVec (fFrame C) p 0 = GroupGrad.gx (-1/2) c d v w d0 d1 d2 d3 (p 0-a) (p 1-b) ∧
    gradVec (fFrame C) p 1 = GroupGrad.gy (-1/2) c d v w d0 d1 d2 d3 (p 0-a) (p 1-b) := by
  dsimp only
  let F := GridEdge.patch (cornerVal C) (cornerGrad C) a b
  have hF := (GridEdge.patch_smooth (cornerVal C) (cornerGrad C) a b).differentiable (by norm_num) p
  have he (i : Fin 2) : gradVec (fFrame C) p i = gradVec F p i := by
    unfold gradVec fFrame
    rw [active]
    subst a; subst b; rfl
  have h := GroupGrad.partials (-1/2) (cornerVal C a b) (cornerVal C (a+1) b)
    (cornerVal C a (b+1)) (cornerVal C (a+1) (b+1)) (arrow C a b) (arrow C (a+1) b)
    (arrow C a (b+1)) (arrow C (a+1) (b+1)) (p 0-a) (p 1-b)
  rw [he, he, axis p 0 (p 0-a) hF, axis p 1 (p 1-b) hF]
  constructor <;> (first | apply Eq.trans _ h.1 | apply Eq.trans _ h.2) <;> congr 1 <;> funext s <;> rw [patch_loc] <;>
    simp [loc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring_nf
end FrameCore

namespace FrameCell

theorem interval (lo hi : ℤ) (k : ℤ) (t : ℝ) (h : lo < hi)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ hi) (hk : k = max lo (min (hi-1) ⌊t⌋)) :
    lo ≤ k ∧ k < hi ∧ (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 := by
  have hl : lo ≤ ⌊t⌋ := Int.le_floor.mpr ht.1
  have hf := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  have hmin : lo ≤ min (hi-1) ⌊t⌋ := le_min (by omega) hl
  rw [max_eq_right hmin] at hk
  rcases le_total (hi-1) ⌊t⌋ with hh | hh
  · rw [min_eq_left hh] at hk
    subst k
    have hc : (↑(hi-1 : ℤ) : ℝ) ≤ ⌊t⌋ := by exact_mod_cast hh
    exact ⟨by omega, by omega, hc.trans hf, by push_cast; linarith [ht.2]⟩
  · rw [min_eq_right hh] at hk
    subst k
    exact ⟨hl, by omega, hf, by linarith⟩

end FrameCell

namespace ConstrSOSP
namespace FrameBoundary
set_option maxHeartbeats 4000000

private theorem natPowCast (n : ℕ) : (↑(2 ^ n : ℕ) : ℤ) = 2 ^ n := by norm_cast

private theorem nEq (n : ℕ) : (gridN n : ℤ) = 6 * (2 : ℤ) ^ n + 6 := by
  simp [gridN]

private theorem nPow (n : ℕ) : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by decide)


theorem left (C : Circuit) (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ gridN C.n) :
    gridColour C a b = .orange ∧ gridArrow C a b = .right := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at hb'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega


theorem bottom (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (ha' : a ≤ gridN C.n)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    gridColour C a b = .green ∧ gridArrow C a b = .up := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at ha'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega

theorem top (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (ha' : a ≤ gridN C.n)
    (hb : (gridN C.n : ℤ) - 1 ≤ b) (hb' : b ≤ gridN C.n) :
    gridColour C a b = .orange ∧ gridArrow C a b = .down := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at ha' hb hb'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega

theorem right (C : Circuit) (a b : ℤ) (ha : (gridN C.n : ℤ) - 1 ≤ a) (ha' : a ≤ gridN C.n)
    (hb : 2 ≤ b) (hb' : b ≤ (gridN C.n : ℤ) - 2) :
    gridColour C a b = .green ∧ gridArrow C a b = .left := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at ha ha' hb'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega

private theorem nLarge (n : ℕ) : (12 : ℤ) ≤ gridN n := by
  rw [nEq]
  have := nPow n
  omega



theorem leftCorner (C : Circuit) (a b : ℤ) (ha : a ≤ 1) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .orange a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .right := by
  have hn := nLarge C.n
  have h := left C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩

theorem bottomCorner (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (hb : b ≤ 1) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .green a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .up := by
  have hn := nLarge C.n
  have h := bottom C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩

theorem topCorner (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (hb : (gridN C.n : ℤ) - 1 ≤ b) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .orange a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .down := by
  have hn := nLarge C.n
  have h := top C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩

theorem rightCorner (C : Circuit) (a b : ℤ) (ha : (gridN C.n : ℤ) - 1 ≤ a)
    (hb : 2 ≤ b) (hb' : b ≤ (gridN C.n : ℤ) - 2) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .green a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .left := by
  have hn := nLarge C.n
  have h := right C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩


end FrameBoundary
end ConstrSOSP

open ConstrSOSP FrameCore

open ConstrSOSP FrameCore
namespace FrameClosed

theorem descent (C : Circuit) (hN : 40 ≤ gridN C.n) (p : Fin 2 → ℝ)
    (box : ∀ j, -(frameM C.n : ℝ) ≤ p j ∧ p j ≤ (gridN C.n : ℝ) + (frameM C.n : ℝ))
    (out : ∃ j, p j ≤ 0 ∨ (gridN C.n : ℝ) ≤ p j) :
    ∃ (i : Fin 2) (d : ℝ), |d| = 1 ∧
      -(frameM C.n : ℝ) ≤ p i+d ∧ p i+d ≤ (gridN C.n : ℝ)+(frameM C.n : ℝ) ∧
      d*gradVec (fFrame C) p i ≤ -(eps0 : ℝ) := by
  let a := idx C (p 0)
  let b := idx C (p 1)
  have hNi : (40 : ℤ) ≤ gridN C.n := by exact_mod_cast hN
  have hNr : (40 : ℝ) ≤ gridN C.n := by exact_mod_cast hN
  have hm : (0 : ℝ) ≤ frameM C.n := by positivity
  have hm' : (frameM C.n : ℝ) ≤ gridN C.n := by exact_mod_cast Nat.div_le_self (gridN C.n) 8
  have cells (i : Fin 2) := FrameCell.interval (-(frameM C.n : ℤ)) ((gridN C.n : ℤ)+frameM C.n)
    (idx C (p i)) (p i) (by omega) (by simpa using box i) rfl
  obtain ⟨al,au,ap,pa⟩ := cells 0
  obtain ⟨bl,bu,bp,pb⟩ := cells 1
  change (a : ℝ) ≤ p 0 at ap
  change p 0 ≤ (a : ℝ)+1 at pa
  change (b : ℝ) ≤ p 1 at bp
  change p 1 ≤ (b : ℝ)+1 at pb
  have hx : 0 ≤ p 0-a ∧ p 0-a ≤ 1 := by constructor <;> linarith
  have hy : 0 ≤ p 1-b ∧ p 1-b ≤ 1 := by constructor <;> linarith
  have outside : a ≤ 0 ∨ (gridN C.n : ℤ)-1 ≤ a ∨ b ≤ 0 ∨ (gridN C.n : ℤ)-1 ≤ b := by
    by_contra! hin
    obtain ⟨i,hi⟩ := out
    have haR : (0:ℝ) < a := by exact_mod_cast hin.1
    have hbR : (0:ℝ) < b := by exact_mod_cast hin.2.2.1
    have haU : (a:ℝ)+1 < gridN C.n := by exact_mod_cast (show a+1 < (gridN C.n : ℤ) by omega)
    have hbU : (b:ℝ)+1 < gridN C.n := by exact_mod_cast (show b+1 < (gridN C.n : ℤ) by omega)
    fin_cases i <;> rcases hi with hi | hi <;> simp at hi <;> linarith
  obtain ⟨gx,gy⟩ := FrameCore.slopes C p a b rfl rfl
  have moveR (room : a ≤ 1) (slope : (eps0 : ℝ) < -gradVec (fFrame C) p 0) :
      ∃ (i : Fin 2) (d : ℝ), |d| = 1 ∧ -(frameM C.n : ℝ) ≤ p i+d ∧
      p i+d ≤ (gridN C.n : ℝ)+(frameM C.n : ℝ) ∧ d*gradVec (fFrame C) p i ≤ -(eps0 : ℝ) := by
    have hr : (a : ℝ) ≤ 1 := by exact_mod_cast room
    refine ⟨0,1,by norm_num,?_,?_,?_⟩ <;> linarith [(box 0).1,(box 0).2]
  have moveL (room : 2 ≤ a) (slope : (eps0 : ℝ) < gradVec (fFrame C) p 0) :
      ∃ (i : Fin 2) (d : ℝ), |d| = 1 ∧ -(frameM C.n : ℝ) ≤ p i+d ∧
      p i+d ≤ (gridN C.n : ℝ)+(frameM C.n : ℝ) ∧ d*gradVec (fFrame C) p i ≤ -(eps0 : ℝ) := by
    have hr : 2 ≤ (a : ℝ) := by exact_mod_cast room
    refine ⟨0,-1,by norm_num,?_,?_,?_⟩ <;> linarith [(box 0).1,(box 0).2]
  have moveU (room : b ≤ 1) (slope : (eps0 : ℝ) < -gradVec (fFrame C) p 1) :
      ∃ (i : Fin 2) (d : ℝ), |d| = 1 ∧ -(frameM C.n : ℝ) ≤ p i+d ∧
      p i+d ≤ (gridN C.n : ℝ)+(frameM C.n : ℝ) ∧ d*gradVec (fFrame C) p i ≤ -(eps0 : ℝ) := by
    have hr : (b : ℝ) ≤ 1 := by exact_mod_cast room
    refine ⟨1,1,by norm_num,?_,?_,?_⟩ <;> linarith [(box 1).1,(box 1).2]
  have moveD (room : 2 ≤ b) (slope : (eps0 : ℝ) < gradVec (fFrame C) p 1) :
      ∃ (i : Fin 2) (d : ℝ), |d| = 1 ∧ -(frameM C.n : ℝ) ≤ p i+d ∧
      p i+d ≤ (gridN C.n : ℝ)+(frameM C.n : ℝ) ∧ d*gradVec (fFrame C) p i ≤ -(eps0 : ℝ) := by
    have hr : 2 ≤ (b : ℝ) := by exact_mod_cast room
    refine ⟨1,-1,by norm_num,?_,?_,?_⟩ <;> linarith [(box 1).1,(box 1).2]
  have aBound : -(frameM C.n : ℝ) ≤ (a:ℝ) := by exact_mod_cast al
  have bBound : -(frameM C.n : ℝ) ≤ (b:ℝ) := by exact_mod_cast bl
  have aBound' : (a:ℝ) < (gridN C.n : ℝ) + frameM C.n := by exact_mod_cast au
  have bBound' : (b:ℝ) < (gridN C.n : ℝ) + frameM C.n := by exact_mod_cast bu
  by_cases hl : a ≤ 0
  · have c0 := FrameBoundary.leftCorner C a b (by omega)
    have c1 := FrameBoundary.leftCorner C (a+1) b (by omega)
    have c2 := FrameBoundary.leftCorner C a (b+1) (by omega)
    have c3 := FrameBoundary.leftCorner C (a+1) (b+1) (by omega)
    simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
    have hs := FrameSlope.right (c := cornerVal C a b) (d := cornerVal C (a+1) b)
      (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
    exact moveR (by omega) (by rwa [gx])
  by_cases hb0 : b ≤ 0
  · by_cases ha1 : a = 1
    · have c0 := FrameBoundary.leftCorner C a b (by omega)
      have c1 := FrameBoundary.bottomCorner C (a+1) b (by omega) (by omega)
      have c2 := FrameBoundary.leftCorner C a (b+1) (by omega)
      have c3 := FrameBoundary.bottomCorner C (a+1) (b+1) (by omega) (by omega)
      simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
      have hs := FrameSlope.belowTurn (c := cornerVal C a b) (d := cornerVal C (a+1) b)
        (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      rcases hs with hs | hs
      · exact moveU (by omega) (by rwa [gy])
      · exact moveR (by omega) (by rwa [gx])
    · have c0 := FrameBoundary.bottomCorner C a b (by omega) (by omega)
      have c1 := FrameBoundary.bottomCorner C (a+1) b (by omega) (by omega)
      have c2 := FrameBoundary.bottomCorner C a (b+1) (by omega) (by omega)
      have c3 := FrameBoundary.bottomCorner C (a+1) (b+1) (by omega) (by omega)
      simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
      have hs := FrameSlope.up (c := cornerVal C a b) (d := cornerVal C (a+1) b)
        (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      exact moveU (by omega) (by rwa [gy])
  by_cases ht : (gridN C.n : ℤ)-1 ≤ b
  · by_cases ha1 : a = 1
    · have c0 := FrameBoundary.leftCorner C a b (by omega)
      have c1 := FrameBoundary.topCorner C (a+1) b (by omega) (by omega)
      have c2 := FrameBoundary.leftCorner C a (b+1) (by omega)
      have c3 := FrameBoundary.topCorner C (a+1) (b+1) (by omega) (by omega)
      simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
      have hs := FrameSlope.aboveTurn (c := cornerVal C a b) (d := cornerVal C (a+1) b)
        (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      rcases hs with hs | hs
      · exact moveD (by omega) (by rwa [gy])
      · exact moveR (by omega) (by rwa [gx])
    · have c0 := FrameBoundary.topCorner C a b (by omega) (by omega)
      have c1 := FrameBoundary.topCorner C (a+1) b (by omega) (by omega)
      have c2 := FrameBoundary.topCorner C a (b+1) (by omega) (by omega)
      have c3 := FrameBoundary.topCorner C (a+1) (b+1) (by omega) (by omega)
      simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
      have hs := FrameSlope.down (c := cornerVal C a b) (d := cornerVal C (a+1) b)
        (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
        (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      exact moveD (by omega) (by rwa [gy])
  have har : (gridN C.n : ℤ)-1 ≤ a := by omega
  by_cases hb1 : b = 1
  · have c0 := FrameBoundary.bottomCorner C a b (by omega) (by omega)
    have c1 := FrameBoundary.bottomCorner C (a+1) b (by omega) (by omega)
    have c2 := FrameBoundary.rightCorner C a (b+1) (by omega) (by omega) (by omega)
    have c3 := FrameBoundary.rightCorner C (a+1) (b+1) (by omega) (by omega) (by omega)
    simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
    have hs := FrameSlope.rightLowerTurn (c := cornerVal C a b) (d := cornerVal C (a+1) b)
      (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
    rcases hs with hs | hs
    · exact moveL (by omega) (by rwa [gx])
    · exact moveU (by omega) (by rwa [gy])
  by_cases hb2 : b = (gridN C.n : ℤ)-2
  · have c0 := FrameBoundary.rightCorner C a b (by omega) (by omega) (by omega)
    have c1 := FrameBoundary.rightCorner C (a+1) b (by omega) (by omega) (by omega)
    have c2 := FrameBoundary.topCorner C a (b+1) (by omega) (by omega)
    have c3 := FrameBoundary.topCorner C (a+1) (b+1) (by omega) (by omega)
    simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
    have hs := FrameSlope.rightUpperTurn (c := cornerVal C a b) (d := cornerVal C (a+1) b)
      (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
      (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
    rcases hs with hs | hs
    · exact moveL (by omega) (by rwa [gx])
    · exact moveD (by omega) (by rwa [gy])
  have c0 := FrameBoundary.rightCorner C a b (by omega) (by omega) (by omega)
  have c1 := FrameBoundary.rightCorner C (a+1) b (by omega) (by omega) (by omega)
  have c2 := FrameBoundary.rightCorner C a (b+1) (by omega) (by omega) (by omega)
  have c3 := FrameBoundary.rightCorner C (a+1) (b+1) (by omega) (by omega) (by omega)
  simp only [FrameCore.arrow, c0.2, c1.2, c2.2, c3.2] at gx gy
  have hs := FrameSlope.left (c := cornerVal C a b) (d := cornerVal C (a+1) b)
    (a := cornerVal C a (b+1)) (b := cornerVal C (a+1) (b+1)) hx hy
    (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
    (by simp only [c0.1,c1.1,c2.1,c3.1,colourPhi,Int.cast_add,Int.cast_one] <;> linarith)
  exact moveL (by omega) (by rwa [gx])
end FrameClosed

namespace ConstrSOSP

private theorem frameGeom_box (z : Fin 2 → ℝ) :
    z ∈ Poly boxA boxB ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  change (∀ j, boxA j ⬝ᵥ z ≤ boxB j) ↔ _
  simp [Fin.forall_fin_succ, dotProduct, Fin.sum_univ_two, boxA, boxB]
  tauto

private theorem frameGeom_grad (f : (Fin 2 → ℝ) → ℝ)
    (S k : ℝ) (a z : Fin 2 → ℝ) (i : Fin 2) :
    gradVec (fun x => f (S • x - a) / k) z i =
      S * gradVec f (S • z - a) i / k := by
  let h := fun x : Fin 2 → ℝ => f (x - a)
  let q := fun x : Fin 2 → ℝ => h (S • x)
  have he : (fun x : Fin 2 → ℝ => f (S • x - a) / k) = k⁻¹ • q := by
    ext x
    simp [q, h, div_eq_inv_mul]
  rw [he]
  unfold gradVec
  rw [fderiv_const_smul_field]
  change k⁻¹ * (fderiv ℝ (fun x : Fin 2 → ℝ => h (S • x)) z (Pi.single i 1)) = _
  rw [fderiv_comp_smul]
  change k⁻¹ * (S * (fderiv ℝ (fun x : Fin 2 → ℝ => f (x - a)) (S • z) (Pi.single i 1))) = _
  rw [fderiv_comp_sub]
  ring

end ConstrSOSP

namespace NormReg
open ConstrSOSP
abbrev E := Fin 2 → ℝ
private theorem grad_scaled (f : E → ℝ) (c : ℝ) (p : E) (i : Fin 2) :
    gradVec (fun v => c * f v) p i = c * gradVec f p i := by
  change fderiv ℝ (c • f) p _ = _
  rw [fderiv_const_smul_field]
  rfl

theorem hess_aff (f : E → ℝ) (S k : ℝ) (a z : E) (i j : Fin 2) :
    hessMat (fun x => f (S • x - a) / k) z i j =
    (S^2/k)*hessMat f (S • z - a) i j := by
  change gradVec (fun w => gradVec (fun x => f (S • x - a)/k) w j) z i = _
  simp_rw [frameGeom_grad]
  have he : (fun w : E => S * gradVec f (S • w-a) j/k) =
      (fun w : E => (S/k)*((fun v => gradVec f v j) (S • w-a)/1)) := by funext w; ring
  rw [he,grad_scaled,frameGeom_grad (fun w => gradVec f w j) S 1 a z i]
  change _ = (S^2/k)*gradVec (fun v => gradVec f v j) (S • z-a) i
  ring

theorem en_scale (s : ℝ) (hs : 0 ≤ s) (v : E) :
    ApproxVI.euclNorm (s • v) = s * ApproxVI.euclNorm v := by
  unfold ApproxVI.euclNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]


end NormReg

namespace ConstrSOSP
private theorem frameGeom_interior_of_raw (n : ℕ) (hN : 40 ≤ gridN n) (z : Fin 2 → ℝ)
    (hz : ∀ i, 0 ≤ (frameS n : ℝ) * z i - (frameM n : ℝ) ∧
      (frameS n : ℝ) * z i - (frameM n : ℝ) ≤ (gridN n : ℝ)) :
    ∀ i, (1 / 12 : ℝ) ≤ z i ∧ z i ≤ 1 - 1 / 12 := by
  have hMnat : gridN n ≤ 10 * frameM n := by unfold frameM; omega
  have hM : (gridN n : ℝ) ≤ 10 * (frameM n : ℝ) := by exact_mod_cast hMnat
  have hS : (frameS n : ℝ) = (gridN n : ℝ) + 2 * (frameM n : ℝ) := by
    simp [frameS]
  have hpos : (0 : ℝ) < frameS n := by
    rw [hS]
    have hn : (0 : ℝ) < gridN n := by exact_mod_cast (by omega : 0 < gridN n)
    positivity
  intro i
  have hi := hz i
  constructor
  · apply le_of_mul_le_mul_left (a := (frameS n : ℝ)) _ hpos
    linarith
  · apply le_of_mul_le_mul_left (a := (frameS n : ℝ)) _ hpos
    linarith

private theorem frameGeom_coord_bound (v : Fin 2 → ℝ) (i : Fin 2) :
    |v i| ≤ ApproxVI.euclNorm v := by
  rw [← Real.sqrt_sq_eq_abs, ApproxVI.euclNorm]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

end ConstrSOSP
namespace Transfer
open ConstrSOSP Filter
open scoped Topology
abbrev E := Fin 2 → ℝ

theorem eq_interior (C : Circuit) (p : E) (hp : ∀ j, 0 < p j ∧ p j < (gridN C.n:ℝ)) :
    fFrame C =ᶠ[𝓝 p] fGrid C := by
  have hi (j : Fin 2) : ∀ᶠ w : E in 𝓝 p, 0 < w j ∧ w j < (gridN C.n:ℝ) :=
    (continuous_apply j).continuousAt (Ioo_mem_nhds (hp j).1 (hp j).2)
  filter_upwards [hi 0,hi 1] with w hx hy
  have eqidx (t : ℝ) (ht : 0<t ∧ t<(gridN C.n:ℝ)) :
      max (-(frameM C.n:ℤ)) (min ((gridN C.n:ℤ)+frameM C.n-1) ⌊t⌋) =
      max 0 (min ((gridN C.n:ℤ)-1) ⌊t⌋) := by
    have hl : (0:ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht.1.le
    have hlt : ⌊t⌋ < (gridN C.n:ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht.2)
    omega
  unfold fFrame fGrid cellInterp
  rw [eqidx _ hx,eqidx _ hy]

theorem jets {f g : E → ℝ} (p : E) (h : f =ᶠ[𝓝 p] g) :
    gradVec f p = gradVec g p ∧ hessMat f p = hessMat g p := by
  constructor
  · ext j; unfold gradVec; rw [h.fderiv_eq]
  · ext i j
    have he : (fun x => fderiv ℝ f x (Pi.single j 1)) =ᶠ[𝓝 p]
        (fun x => fderiv ℝ g x (Pi.single j 1)) := by
      filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx using congrArg (fun l : E →L[ℝ] ℝ => l (Pi.single j 1)) hx
    unfold hessMat
    rw [he.fderiv_eq]

set_option maxRecDepth 4096 in
theorem from_grid (C : Circuit) (hN : 10^40 ≤ gridN C.n)
    (classify : ∀ z : E, (∀ i, 0 < z i ∧ z i < (gridN C.n:ℝ)) →
      ApproxVI.euclNorm (gradVec (fGrid C) z) ≤ (eps0:ℝ) →
      (∀ y : E, ApproxVI.euclNorm y = 1 →
       -(eps0:ℝ) ≤ y ⬝ᵥ (hessMat (fGrid C) z).mulVec y) → InGroupXCell C z)
    (z : E) (hz : IsSOSP boxA boxB (epsF (gridN C.n):ℝ) (sqrtEpsF (gridN C.n):ℝ) z
      (gradVec (Fnorm C) z) (hessMat (Fnorm C) z)) :
    (∀ i, (1/12:ℝ) ≤ z i ∧ z i ≤ 11/12) ∧ InGroupXCell C (fun i => (frameS C.n:ℝ)*z i - (frameM C.n:ℝ)) := by
  let N : ℝ := gridN C.n
  let S : ℝ := frameS C.n
  let M : ℝ := frameM C.n
  let a : E := fun _ => M
  let u : E := S • z - a
  let k := (c0:ℝ)*N^4
  have N1 : (1:ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ gridN C.n by omega)
  have hn : 0<N := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsD : S = N+2*M := by simp [S,N,M,frameS]
  have hS : 0 < S := by linarith
  have hSN : N ≤ S := by linarith
  have hk : 0 < k := by dsimp [k,c0]; positivity
  have hu (i : Fin 2) : -(frameM C.n:ℝ) ≤ u i ∧ u i ≤ (gridN C.n:ℝ)+frameM C.n := by
    have h := (frameGeom_box _).mp (interior_subset hz.1) i
    change -M ≤ S*z i-M ∧ S*z i-M ≤ N+M
    constructor <;> linarith [mul_nonneg hS.le h.1, mul_le_mul_of_nonneg_left h.2 hS.le]
  have hg : gradVec (Fnorm C) z = (S/k) • gradVec (fFrame C) u := by
    ext i
    change gradVec (fun x => fFrame C (S • x-a)/k) z i = (S/k)*gradVec (fFrame C) u i
    rw [frameGeom_grad]; dsimp [u]; ring
  have hh : hessMat (Fnorm C) z = (S^2/k) • hessMat (fFrame C) u := by
    ext i j; exact NormReg.hess_aff _ _ _ _ _ _ _
  have hg0 := hz.2.1
  rw [hg, NormReg.en_scale _ (div_nonneg hS.le hk.le)] at hg0
  have small : (epsF (gridN C.n):ℝ) < (S/k)*(eps0:ℝ) := by
    change ((eps0^2/(c0^2*(gridN C.n:ℚ)^4):ℚ):ℝ) < _
    push_cast
    change (eps0:ℝ)^2/((c0:ℝ)^2*N^4) < S/k*eps0
    dsimp [k]; norm_num [c0,eps0]; field_simp; linarith
  have gsmall : ApproxVI.euclNorm (gradVec (fFrame C) u) < (eps0:ℝ) :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt hg0 small) (div_nonneg hS.le hk.le)
  have inside : ∀ i, 0 < u i ∧ u i < (gridN C.n:ℝ) := by
    by_contra! h
    have hout : ∃ i, u i ≤ 0 ∨ (gridN C.n:ℝ) ≤ u i := by
      obtain ⟨i,hi⟩ := h
      exact ⟨i,by by_cases e : 0 < u i; exact Or.inr (hi e); exact Or.inl (le_of_not_gt e)⟩
    obtain ⟨i,d,hd,_,_,hg'⟩ := FrameClosed.descent C (by omega) u hu hout
    have ha := (frameGeom_coord_bound (gradVec (fFrame C) u) i).trans_lt gsmall
    rw [abs_lt] at ha
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with hd|hd <;> rw [hd] at hg' <;> linarith
  have he := jets u (eq_interior C u inside)
  constructor
  · intro i
    have hm := frameGeom_interior_of_raw C.n (by omega) z (fun j => ⟨(inside j).1.le,(inside j).2.le⟩) i
    exact ⟨hm.1,by linarith [hm.2]⟩
  apply classify u inside
  · rw [← he.1]; exact gsmall.le
  · intro y hy
    have hc := hz.2.2 y hy
    rw [hh, Matrix.smul_mulVec, dotProduct_smul] at hc
    rw [← he.2]
    have hfac : 0 < S^2/k := div_pos (sq_pos_of_pos hS) hk
    apply le_of_mul_le_mul_left (a := S^2/k) _ hfac
    apply le_trans _ hc
    change S^2/k*(-(eps0:ℝ)) ≤ -((eps0/(c0*(gridN C.n:ℚ)^2):ℚ):ℝ)
    push_cast
    change S^2/k*(-(eps0:ℝ)) ≤ -((eps0:ℝ)/((c0:ℝ)*N^2))
    dsimp [k]; norm_num [c0,eps0]; field_simp; nlinarith only [sq_nonneg (S-N),mul_le_mul_of_nonneg_right hSN hn.le]
end Transfer

open ConstrSOSP in
theorem solution (C : Circuit) (hC : C.WF) (h1 : 1 < C.app 1)
    (hN : 10 ^ 40 ≤ gridN C.n) (z : Fin 2 → ℝ)
    (hz : IsSOSP boxA boxB ((epsF (gridN C.n) : ℚ) : ℝ) ((sqrtEpsF (gridN C.n) : ℚ) : ℝ) z
      (gradVec (Fnorm C) z) (hessMat (Fnorm C) z)) :
    (∀ i, (1 / 12 : ℝ) ≤ z i ∧ z i ≤ 11 / 12) ∧
      InGroupXCell C (fun i => (frameS C.n : ℝ) * z i - (frameM C.n : ℝ)) := by
  exact Transfer.from_grid C hN (groupX_localisation C hC h1 hN).2 z hz
#print axioms solution
