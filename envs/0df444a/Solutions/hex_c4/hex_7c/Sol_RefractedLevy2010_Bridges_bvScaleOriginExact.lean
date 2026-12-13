-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvScaleOriginExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:11:59.948425+00:00
-- url     : https://prove2.me/submissions/b9c5565b-00ce-45aa-9aa1-fc72c8552378

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_eb.hex_4c.Thm_Kyprianou_Ch08_StageB_laplaceScaleAbelianOriginV1
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Theorems.hex_f9.hex_bc.Thm_AvramDividend_Classical_unbounded_psi_discount_denominator_eventually_linear

open MeasureTheory Filter Set AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    W 0 = X.drift⁻¹ := by
  let δ := X.drift/2
  have hδ : RefractedLevy2010.Standing X δ := ⟨half_pos hd,fun _ => half_lt_self hd⟩
  let A : ℝ → ℝ := fun θ => X.ψ θ - q
  let F : ℝ → ℝ := fun θ => θ / A θ
  have hWm : Measurable W := by
    let W' : ℝ → ℝ := fun y => W (max 0 y)
    have hc : Continuous W' :=
      hW.2.2.1.comp_continuous (continuous_const.max continuous_id)
        (fun y => mem_Ici.mpr (le_max_left 0 y))
    have he : W = fun y => if 0 ≤ y then W' y else 0 := by
      funext y
      by_cases hy : 0 ≤ y
      · simp [hy,W']
      · simp [hy,hW.1 y (lt_of_not_ge hy)]
    rw [he]
    exact hc.measurable.ite measurableSet_Ici measurable_const
  obtain ⟨β,hβ,htail⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hAb := Kyprianou.Ch08.StageB.laplaceScaleAbelianOriginV1 W hWm
    (hW.2.2.1 0 (mem_Ici.mpr le_rfl)) hW.2.1 hW.2.2.2.1 β hβ0
    (by simpa only [neg_mul] using (hW.2.2.2.2 β hβ0.le (htail β le_rfl).2).1)
  have hF : Tendsto F atTop (𝓝 (W 0)) := by
    refine hAb.congr' (eventually_atTop.mpr ⟨β,fun θ hθ => ?_⟩)
    simp only [neg_mul]
    rw [(hW.2.2.2.2 θ (hβ0.le.trans hθ) (htail θ hθ).2).2]
    rfl
  have hB := bv_exponent_gap_div_tendsto_zero X hBV
  have hq0 : Tendsto (fun θ : ℝ => q/θ) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul q
  have hN : Tendsto (fun θ : ℝ => A θ / θ) atTop (𝓝 X.drift) := by
    have hh : Tendsto (fun θ : ℝ => X.drift - (X.drift*θ-X.ψ θ)/θ - q/θ)
        atTop (𝓝 X.drift) := by simpa only [sub_zero] using (tendsto_const_nhds.sub hB).sub hq0
    refine hh.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun θ hθ => ?_)
    dsimp [A]
    field_simp [hθ.ne']
    <;> ring
  have hInv := hN.inv₀ hd.ne'
  have hf' : Tendsto F atTop (𝓝 X.drift⁻¹) :=
    hInv.congr (fun θ => by simp only [F,inv_div])
  exact tendsto_nhds_unique hF hf'
