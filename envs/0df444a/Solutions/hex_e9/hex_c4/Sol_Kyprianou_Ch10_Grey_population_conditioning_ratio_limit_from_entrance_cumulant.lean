-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_conditioning_ratio_limit_from_entrance_cumulant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:59:57.999482+00:00
-- url     : https://prove2.me/submissions/248af559-f808-473d-937a-af22239d7866

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_37.hex_48.Thm_Kyprianou_Ch10_Bridges_integrated_small_rate_survival_ratio
import Theorems.hex_03.hex_4d.Thm_Kyprianou_Ch10_Grey_normalized_laplace_deficit_from_cumulant_slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Time)
    (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) P) (A : Set Ω)
    (x : Time) (hx : 0 < x) (v φ : Time → Time) (c : ℝ) (hc : 0 < c)
    (hv : Tendsto v atTop (nhdsWithin (0 : Time) (Ioi 0)))
    (hφ : Tendsto φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (hslope : Tendsto (fun q : Time => (φ q : ℝ) / (q : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds c)) :
    Tendsto (fun s : Time =>
      (∫ w in A, 1 - Real.exp (-((v s : ℝ)*(Z w : ℝ))) ∂P) /
      (1 - Real.exp (-((φ (v s) : ℝ)*(x : ℝ))))) atTop
      (nhds (c⁻¹ * (∫ w in A, (Z w : ℝ)/(x : ℝ) ∂P))) := by
  let d := fun q : Time => 1 - Real.exp (-((q : ℝ)*(x : ℝ)))
  let N := fun q : Time => ∫ w in A, 1 - Real.exp (-((q : ℝ)*(Z w : ℝ))) ∂P
  have HD : Tendsto (fun q : Time => d (φ q) / d q) (nhdsWithin (0 : Time) (Ioi 0)) (nhds c) :=
    Kyprianou.Ch10.Grey.normalized_laplace_deficit_from_cumulant_slope x hx φ c hφ hslope
  have H := (Kyprianou.Ch10.Bridges.integrated_small_rate_survival_ratio
    (P.restrict A) Z hZ hI.restrict x hx).comp hv
  have H' : Tendsto (fun s : Time => N (v s) / d (v s)) atTop
      (nhds (∫ w in A, (Z w : ℝ)/(x : ℝ) ∂P)) := by
    convert H using 1
    funext s
    exact (integral_div _ _).symm
  have HT := H'.div (HD.comp hv) hc.ne'
  have he : (∫ w in A, (Z w : ℝ)/(x : ℝ) ∂P) / c =
      c⁻¹ * (∫ w in A, (Z w : ℝ)/(x : ℝ) ∂P) := by
    rw [div_eq_mul_inv,mul_comm]
  rw [he] at HT
  refine HT.congr' ?_
  have Hpos : ∀ᶠ s : Time in atTop, 0 < v s := hv.eventually self_mem_nhdsWithin
  have HPpos : ∀ᶠ s : Time in atTop, 0 < φ (v s) := (hφ.comp hv).eventually self_mem_nhdsWithin
  have hp (q : Time) (hq : 0 < q) : d q ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hx))))
  filter_upwards [Hpos,HPpos] with s hs hb
  have h1 := hp (v s) hs
  have h2 := hp (φ (v s)) hb
  change (N (v s) / d (v s)) / (d (φ (v s)) / d (v s)) = N (v s) / d (φ (v s))
  field_simp
