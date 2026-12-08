-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.bvInfiniteOriginSecant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:14.530273+00:00
-- url     : https://prove2.me/submissions/45c17833-cd6f-4d49-bdd1-cbbecffc44cf

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_ff.hex_33.Thm_Noba2018_Periodic_Bridges_rightSecantFromLaplacePair
import Theorems.hex_ce.hex_a4.Thm_Noba2018_Periodic_Bridges_bvLaplaceDeficitPair
import Theorems.hex_f9.hex_81.Thm_Noba2018_Periodic_Bridges_laplacePairConstants
import Theorems.hex_fa.hex_5b.Thm_Noba2018_Periodic_Bridges_bvNegativeDeficitGrowth
import Theorems.hex_32.hex_9b.Thm_Noba2018_Periodic_Bridges_bvScaleMinusOriginTransform
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hν : L.ν (Iio (0 : ℝ)) = ⊤) :
    rightSlopeZero W = ⊤ := by
  let d := L.drift
  let F (t : ℝ) := W t-W 0
  let N (θ : ℝ) := q+∫ y in Iio (0 : ℝ), (1-Real.exp (θ*y)) ∂L.ν
  let D (θ : ℝ) := d*(L.ψ θ-q)
  let A (θ : ℝ) := N θ/(θ*D θ)
  let G (θ : ℝ) := ∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t
  have hd : 0 < d := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
  obtain ⟨hNm,hNat⟩ := Noba2018.Periodic.Bridges.bvNegativeDeficitGrowth L hBV hν
  have hm : MonotoneOn N (Ioi 0) := by
    intro x hx y hy hxy
    simpa only [N,add_comm q] using add_le_add_left (hNm (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) hxy) q
  have hNlim : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    have he := (tendsto_atTop.1 hNat) (z-q)
    filter_upwards [he] with θ hθ
    dsimp [N]
    linarith
  have hQ : Tendsto (fun θ : ℝ => q/θ) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul q)
  have hc : Tendsto (fun _ : ℝ => d) atTop (𝓝 d) := tendsto_const_nhds
  have hGap := bv_exponent_gap_div_tendsto_zero L hBV
  have hDlim : Tendsto (fun θ => D θ/θ) atTop (𝓝 (d^2)) := by
    have H := ((hc.sub hGap).sub hQ).const_mul d
    have H' : Tendsto (fun θ : ℝ => d*(d-(d*θ-L.ψ θ)/θ-q/θ)) atTop (𝓝 (d^2)) := by
      simpa [pow_two] using H
    apply H'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
    dsimp [D]
    field_simp [hθ.ne'] <;> ring
  obtain ⟨hA,hAg⟩ := Noba2018.Periodic.Bridges.bvLaplaceDeficitPair N D (d^2)
    (pow_pos hd 2) hm hNlim hDlim
  have hRoot := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL q hq
  have hLap : ∀ᶠ θ : ℝ in atTop,
      IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧ G θ = A θ := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (phi L q)] with θ hθ hf
    exact Noba2018.Periodic.Bridges.bvScaleMinusOriginTransform L hL q W hW hBV θ hθ
      ((hRoot.2.2 θ (zero_le_one.trans hθ)).1 hf)
  have h16 : Tendsto (fun θ : ℝ => 16*θ) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop (z/16)] with θ hθ
    linarith
  have hPair : ∀ᶠ θ : ℝ in atTop,
      IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧
      IntegrableOn (fun t => Real.exp (-(16*θ)*t)*F t) (Ioi 0) ∧
      (1/4096)*G θ ≤ G (16*θ) := by
    filter_upwards [hLap,h16.eventually hLap,hA] with θ a b p
    have hb : G (16*θ) = A (16*θ) := b.2
    exact ⟨a.1,b.1,by rw [a.2,hb]; exact p⟩
  have hLg : Tendsto (fun θ : ℝ => θ^2*G θ) atTop atTop := by
    apply hAg.congr'
    filter_upwards [hLap] with θ hθ
    rw [hθ.2]
  have hF0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x :=
    sub_nonneg.mpr (hW.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
  have hFm : MonotoneOn F (Ici 0) := fun x hx y hy hxy =>
    sub_le_sub_right (hW.2.2.2.1 hx hy hxy) (W 0)
  have hlim := Noba2018.Periodic.Bridges.rightSecantFromLaplacePair F 16 (1/4096)
    (by norm_num) Noba2018.Periodic.Bridges.laplacePairConstants hF0 hFm hPair hLg
  simpa only [rightSlopeZero,F,Function.comp_def] using (EReal.tendsto_coe_atTop.comp hlim).liminf_eq
