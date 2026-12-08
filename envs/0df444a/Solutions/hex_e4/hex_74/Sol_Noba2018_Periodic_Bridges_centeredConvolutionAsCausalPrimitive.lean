-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.centeredConvolutionAsCausalPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:15:42.40907+00:00
-- url     : https://prove2.me/submissions/246322d6-29d3-403d-9c06-1cf25ec78311

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_7f.hex_bc.Thm_Noba2018_Periodic_Bridges_positiveCausalTriangleFubini
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hV : ContinuousOn V (Ici 0))
    (s : ℝ) (hs : 0 < s) :
    convolution W V b (b+s)-W b*Wbar V s =
      ∫ u in Ioo (0:ℝ) s, deriv W (b+u)*Wbar V (s-u) := by
  let ρ (u : ℝ) := deriv W (b+u)
  have hc : ContinuousOn (fun u : ℝ => W (b+u)) (Ici 0) :=
    hW.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun u hu => by exact hb.trans_le (le_add_of_nonneg_right hu))
  have hρ : ContinuousOn ρ (Ici 0) :=
    (hW.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
      (continuous_const.add continuous_id).continuousOn
      (fun u hu => by exact hb.trans_le (le_add_of_nonneg_right hu))
  have hVi : IntervalIntegrable V volume 0 s :=
    (hV.mono (show Icc 0 s ⊆ Ici 0 from fun _ ht => ht.1)).intervalIntegrable_of_Icc hs.le
  have hρi (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable ρ volume 0 t :=
    (hρ.mono (show Icc 0 t ⊆ Ici 0 from fun _ hu => hu.1)).intervalIntegrable_of_Icc ht
  have F (t : ℝ) (ht : 0 ≤ t) :
      ∫ u in (0:ℝ)..t, ρ u = W (b+t)-W b := by
    have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) t) :
        HasDerivAt (fun z : ℝ => W (b+z)) (ρ u) u := by
      have hp : 0 < b+u := add_pos hb hu.1
      have Hd := ((hW.differentiableOn_one _ hp).differentiableAt (Ioi_mem_nhds hp)).hasDerivAt
      simpa only [ρ,Function.comp_def,id_eq,mul_one] using Hd.comp u ((hasDerivAt_id u).const_add b)
    simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hc.mono (show Icc 0 t ⊆ Ici 0 from fun _ hu => hu.1)) hd (hρi t ht)
  have hcW : ContinuousOn (fun y : ℝ => V y*W (b+s-y)) (Icc 0 s) := by
    exact (hV.mono (show Icc 0 s ⊆ Ici 0 from fun _ h => h.1)).mul
      (hW.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
        (fun y hy => by change 0 < b+s-y; linarith [hy.2]))
  have hi : IntervalIntegrable (fun y : ℝ => V y*W (b+s-y)) volume 0 s :=
    hcW.intervalIntegrable_of_Icc hs.le
  have he (y : ℝ) : V y*W (b+s-y)-W b*V y = V y*(W (b+s-y)-W b) := by ring
  unfold Noba2018.Periodic.convolution
  rw [if_neg (by linarith : ¬ b+s ≤ b),show b+s-b=s by ring,Wbar]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi (hVi.const_mul (W b))]
  simp_rw [he]
  have H : (∫ y in (0:ℝ)..s, V y*(W (b+s-y)-W b)) =
      ∫ y in (0:ℝ)..s, V y*(∫ u in (0:ℝ)..(s-y), ρ u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.le]
    intro y hy
    change V y * (W (b+s-y)-W b) = V y * (∫ u in (0:ℝ)..(s-y), ρ u)
    rw [F _ (sub_nonneg.mpr hy.2),show b+(s-y)=b+s-y by ring]
  rw [H,Noba2018.Periodic.Bridges.positiveCausalTriangleFubini V ρ s hs.le hVi (hρi s hs.le)]
  rw [intervalIntegral.integral_of_le hs.le,integral_Ioc_eq_integral_Ioo] <;> rfl
