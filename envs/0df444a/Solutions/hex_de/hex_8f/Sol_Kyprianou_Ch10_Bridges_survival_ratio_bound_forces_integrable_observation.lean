-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.survival_ratio_bound_forces_integrable_observation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:30:33.266057+00:00
-- url     : https://prove2.me/submissions/b25731a8-15ef-4718-a91f-54523d063acb

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (x : Time) (hx : 0 < x)
    (Φ : Time → Time)
    (hΦ : Tendsto Φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (C : Mass) (hC : C ≠ ⊤)
    (hBound : ∀ᶠ q : Time in nhdsWithin (0 : Time) (Ioi 0),
      (∫⁻ w, ENNReal.ofReal ((1 - Real.exp (-((Φ q : ℝ) * (Z w : ℝ)))) /
        (1 - Real.exp (-((Φ q : ℝ) * (x : ℝ))))) ∂μ) ≤ C) :
    Integrable (fun w => (Z w : ℝ)) μ := by
  let F := fun r z : Time =>
    (1 - Real.exp (-((r : ℝ) * (z : ℝ)))) / (1 - Real.exp (-((r : ℝ) * (x : ℝ))))
  let E := fun r z : Time => (1 - Real.exp (-((r : ℝ) * (z : ℝ)))) / (r : ℝ)
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hlim (z : Time) : Tendsto (fun r => F r z)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ((z : ℝ)/(x : ℝ))) := by
    have h1 : Tendsto (fun r => E r z) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (z : ℝ)) :=
      (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).2.2
    have h2 : Tendsto (fun r => E r x) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (x : ℝ)) :=
      (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero x).2.2
    apply (h1.div h2 hxR.ne').congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with r hr
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from ne_of_gt hr)
    simp [E,F,div_div_div_cancel_right₀ hr']
  let G := fun q w => ENNReal.ofReal (F (Φ q) (Z w))
  let l := nhdsWithin (0 : Time) (Ioi 0)
  have hm (q : Time) : Measurable (G q) := by dsimp [G,F]; fun_prop
  have hl (w : Ω) : Tendsto (fun q => G q w) l (nhds (ENNReal.ofReal ((Z w : ℝ) / (x : ℝ)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hlim (Z w)).comp hΦ)
  have hfinite : (∫⁻ w, ENNReal.ofReal ((Z w : ℝ) / (x : ℝ)) ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hC
    calc
      _ = ∫⁻ w, liminf (fun q => G q w) l ∂μ := lintegral_congr fun w => (hl w).liminf_eq.symm
      _ ≤ liminf (fun q => ∫⁻ w, G q w ∂μ) l := lintegral_liminf_le hm
      _ ≤ C := liminf_le_of_frequently_le (show ∃ᶠ q in l, (∫⁻ w, G q w ∂μ) ≤ C from hBound.frequently)
  have hI : Integrable (fun w => (Z w : ℝ) / (x : ℝ)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop : AEStronglyMeasurable
      (fun w => (Z w : ℝ) / (x : ℝ)) μ)
      (Eventually.of_forall fun w => div_nonneg (Z w).coe_nonneg x.coe_nonneg)).mp hfinite
  simpa only [div_mul_cancel₀ _ hxR.ne'] using hI.mul_const (x : ℝ)
