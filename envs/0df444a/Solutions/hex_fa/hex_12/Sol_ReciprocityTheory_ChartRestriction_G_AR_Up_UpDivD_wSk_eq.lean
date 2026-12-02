-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD.wSk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:34:32.625904+00:00
-- url     : https://prove2.me/submissions/55290723-e053-484d-8eb2-ba5ab5adf80e

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_37.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfD
import Theorems.hex_21.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_phla_add
import Theorems.hex_4a.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_phla_nsmul
import Theorems.hex_93.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_Sw_pos
import Theorems.hex_6e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_sumL_eq
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
namespace UpDivD
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private lemma dmin_ne_zero_of_mem_dom (X : Data E r) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ)
    (i : Fin (r + 1)) : dmin X.Gm x τ i ≠ 0 := by
  have h' : ∀ τ : X.Ψ, (mat x τ).det ≠ 0 ∧ ∀ i : Fin (r + 1), 0 < psgn X.p0 i * (dmin X.Gm x τ i).re := hx
  intro h0
  have := (h' τ).2 i
  rw [h0, Complex.zero_re, mul_zero] at this
  exact lt_irrefl _ this
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (x0 : Frame X.Ψ r) (bb : ℝ)
private lemma mul_div_exp_mul_rpow_neg_eq_mul_rpow_mul_exp {D f A B T Ss Sw b : ℝ} (hD : 0 < D) (hSs : 0 < Ss) (hSw : 0 < Sw) :
    D * (f / Real.exp (-b) * (Real.exp (-(A + T * B)) * (Real.exp (-B) * Sw) ^ (-T) *
      (Real.exp (-B) * Ss / (Real.exp (-B) * Sw)) ^ (-(T - 1 / 2)))) =
      f * Ss ^ (-(T - 1 / 2)) * Real.exp (-(A - Real.log D + 1 / 2 * Real.log Sw - b)) := by
  have e1 : Real.exp (-B) * Ss / (Real.exp (-B) * Sw) = Ss / Sw :=
    mul_div_mul_left _ _ (Real.exp_pos _).ne'
  have h1 : Real.exp (-(A + T * B)) * Real.exp (-B * -T) = Real.exp (-A) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Sw ^ (-T) / Sw ^ (-(T - 1 / 2)) = Real.exp (-(1 / 2 * Real.log Sw)) := by
    rw [Real.rpow_def_of_pos hSw, Real.rpow_def_of_pos hSw, ← Real.exp_sub]
    congr 1
    ring
  have h3 : Real.exp (-(A - Real.log D + 1 / 2 * Real.log Sw - b)) =
      Real.exp (-A) * D * Real.exp (-(1 / 2 * Real.log Sw)) * Real.exp b := by
    rw [show -(A - Real.log D + 1 / 2 * Real.log Sw - b) =
        -A + Real.log D + -(1 / 2 * Real.log Sw) + b by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hD]
  have h4 : f / Real.exp (-b) = f * Real.exp b := by rw [Real.exp_neg, div_inv_eq_mul]
  rw [e1, Real.mul_rpow (Real.exp_pos _).le hSw.le, Real.div_rpow hSs.le hSw.le, ← Real.exp_mul, h4, h3]
  calc _ = D * f * Real.exp b * (Real.exp (-(A + T * B)) * Real.exp (-B * -T)) * Ss ^ (-(T - 1 / 2)) *
        (Sw ^ (-T) / Sw ^ (-(T - 1 / 2))) := by ring
    _ = _ := by rw [h1, h2]; ring
end UpDivD
end ReciprocityTheory.ChartRestriction.G.AR.Up
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (x0 : Frame X.Ψ r) (bb : ℝ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD
theorem _root_.solution {z : V (nd X)} (hz : z ∈ OmF X x0) (hs : 0 < Ss X Xa Fl x0 z) (F : V (nd X) → ℂ) :
    ENNReal.ofReal (densF X x0 z) * (ENNReal.ofReal (‖F z‖ ^ 2 / kaF X x0 bb z) * WSk X Xa Fl (cpt X x0 z)) =
      ENNReal.ofReal (‖F z‖ ^ 2 * Ss X Xa Fl x0 z ^ (-((Xa.T : ℝ) - 1 / 2)) * Real.exp (-ph0 X Xa x0 bb z)) := by
  have hx : cpt X x0 z ∈ X.dom := hz
  have hSw := Sw_pos X Xa x0 hz
  have hW := sumL_eq X Xa x0 hz Xa.w
  have hS := sumL_eq X Xa x0 hz Fl.s
  have hd : 0 < densF X x0 z := by
    unfold densF
    exact Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ =>
      zpow_pos (norm_pos_iff.mpr (dmin_ne_zero_of_mem_dom X hx τ _)) _
  unfold Sw at hSw
  unfold Ss at hs
  rw [WSk, if_pos hx, phla_add X hx, phla_nsmul X hx, hW, hS]
  unfold kaF
  rw [ENNReal.ofReal_rpow_of_pos (mul_pos (Real.exp_pos _) hSw),
    ENNReal.ofReal_rpow_of_pos (div_pos (mul_pos (Real.exp_pos _) hs) (mul_pos (Real.exp_pos _) hSw))]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hd.le]
  congr 1
  unfold ph0 Ss Sw
  rw [neg_mul]
  exact mul_div_exp_mul_rpow_neg_eq_mul_rpow_mul_exp hd hs hSw
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD
