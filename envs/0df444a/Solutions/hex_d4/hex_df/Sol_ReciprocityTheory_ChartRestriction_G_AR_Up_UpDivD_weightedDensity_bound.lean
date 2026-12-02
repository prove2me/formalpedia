-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD.weightedDensity_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:34:35.557227+00:00
-- url     : https://prove2.me/submissions/3397f2fe-7c1b-4d18-9420-509377f60af2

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
private lemma mul_div_exp_le_pow_mul_rpow_of_exp_neg_mul_le {D f A B n Ss Sw b Cs Cw : ℝ} (hD : 0 < D) (hSs : 0 < Ss) (hSw : 0 < Sw)
    (hn : 1 / 2 ≤ n) (hCs : Real.exp (-B) * Ss ≤ Cs) (hCw : Real.exp (-B) * Sw ≤ Cw) (hf : 0 ≤ f) :
    D * (f / Real.exp (-b) * Real.exp (-(A + n * B))) ≤
      Cs ^ (n - 1 / 2) * Cw ^ (1 / 2 : ℝ) *
        (f * Ss ^ (-(n - 1 / 2)) * Real.exp (-(A - Real.log D + 1 / 2 * Real.log Sw - b))) := by
  have hE := Real.exp_pos (-B)
  have hCs0 : 0 ≤ Cs := le_trans (mul_nonneg hE.le hSs.le) hCs
  have hCw0 : 0 ≤ Cw := le_trans (mul_nonneg hE.le hSw.le) hCw
  have hs' : Real.exp (-B) ≤ Cs / Ss := (le_div_iff₀ hSs).mpr hCs
  have hw' : Real.exp (-B) ≤ Cw / Sw := (le_div_iff₀ hSw).mpr hCw
  have hsplit : Real.exp (-(n * B)) = Real.exp (-B) ^ (n - 1 / 2) * Real.exp (-B) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hE, ← Real.exp_mul]
    congr 1
    ring
  have hk1 : Real.exp (-B) ^ (n - 1 / 2) ≤ Cs ^ (n - 1 / 2) * Ss ^ (-(n - 1 / 2)) := by
    calc Real.exp (-B) ^ (n - 1 / 2) ≤ (Cs / Ss) ^ (n - 1 / 2) :=
          Real.rpow_le_rpow hE.le hs' (by linarith)
      _ = Cs ^ (n - 1 / 2) * Ss ^ (-(n - 1 / 2)) := by
          rw [Real.div_rpow hCs0 hSs.le, Real.rpow_neg hSs.le, div_eq_mul_inv]
  have hk2 : Real.exp (-B) ^ (1 / 2 : ℝ) ≤ Cw ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 * Real.log Sw)) := by
    calc Real.exp (-B) ^ (1 / 2 : ℝ) ≤ (Cw / Sw) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hE.le hw' (by norm_num)
      _ = Cw ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 * Real.log Sw)) := by
          rw [Real.div_rpow hCw0 hSw.le, div_eq_mul_inv, ← Real.rpow_neg hSw.le,
            Real.rpow_def_of_pos hSw]
          congr 2
          ring
  have h3 : Real.exp (-(A - Real.log D + 1 / 2 * Real.log Sw - b)) =
      Real.exp (-A) * D * Real.exp (-(1 / 2 * Real.log Sw)) * Real.exp b := by
    rw [show -(A - Real.log D + 1 / 2 * Real.log Sw - b) =
        -A + Real.log D + -(1 / 2 * Real.log Sw) + b by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hD]
  have h4 : f / Real.exp (-b) = f * Real.exp b := by rw [Real.exp_neg, div_inv_eq_mul]
  have h5 : Real.exp (-(A + n * B)) = Real.exp (-A) * Real.exp (-(n * B)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, h4, h5, hsplit]
  have hprod := mul_le_mul hk1 hk2 (by positivity)
    (mul_nonneg (Real.rpow_nonneg hCs0 _) (Real.rpow_nonneg hSs.le _))
  have hc : 0 ≤ D * f * Real.exp b * Real.exp (-A) := by positivity
  calc _ = D * f * Real.exp b * Real.exp (-A) *
        (Real.exp (-B) ^ (n - 1 / 2) * Real.exp (-B) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ D * f * Real.exp b * Real.exp (-A) *
        (Cs ^ (n - 1 / 2) * Ss ^ (-(n - 1 / 2)) *
          (Cw ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 * Real.log Sw)))) := mul_le_mul_of_nonneg_left hprod hc
    _ = _ := by ring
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
theorem _root_.solution {z : V (nd X)} (hz : z ∈ OmF X x0) (hs : 0 < Ss X Xa Fl x0 z) (H : V (nd X) → ℂ)
    {Cs Cw : ℝ} (hCs : ∑ k, X.pnorm Xa.L (Fl.s k) (cpt X x0 z) ^ 2 ≤ Cs)
    (hCw : ∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2 ≤ Cw) (hn : (1 / 2 : ℝ) ≤ (nd X : ℝ)) :
    ENNReal.ofReal (densF X x0 z) * (ENNReal.ofReal (‖H z‖ ^ 2 / kaF X x0 bb z) * weightFunctionOnFrames X Xa (cpt X x0 z)) ≤
      ENNReal.ofReal (Cs ^ ((nd X : ℝ) - 1 / 2) * Cw ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (‖H z‖ ^ 2 * Ss X Xa Fl x0 z ^ (-((nd X : ℝ) - 1 / 2)) *
          Real.exp (-ph0 X Xa x0 bb z)) := by
  have hx : cpt X x0 z ∈ X.dom := hz
  have hSw := Sw_pos X Xa x0 hz
  have hd : 0 < densF X x0 z := by
    unfold densF
    exact Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ =>
      zpow_pos (norm_pos_iff.mpr (dmin_ne_zero_of_mem_dom X hx τ _)) _
  rw [sumL_eq X Xa x0 hz Fl.s] at hCs
  rw [sumL_eq X Xa x0 hz Xa.w] at hCw
  unfold Sw at hSw
  unfold Ss at hs
  have hCs0 : 0 < Cs := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hs) hCs
  have hCw0 : 0 < Cw := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hSw) hCw
  rw [weightFunctionOnFrames, phla_add X hx, phla_nsmul X hx]
  unfold kaF
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hd.le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold ph0 Ss Sw
  rw [neg_mul]
  exact mul_div_exp_le_pow_mul_rpow_of_exp_neg_mul_le hd hs hSw hn hCs hCw (sq_nonneg _)
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD
