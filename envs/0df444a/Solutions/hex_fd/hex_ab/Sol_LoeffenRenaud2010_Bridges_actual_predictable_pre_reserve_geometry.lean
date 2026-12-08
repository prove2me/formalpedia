-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_predictable_pre_reserve_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:54:52.478959+00:00
-- url     : https://prove2.me/submissions/887c4884-18ca-4513-be60-d9945d0febe6

import Theorems.hex_f0.hex_0a.Thm_LoeffenRenaud2010_Bridges_left_reserve_nonnegative_before_original_ruin
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : Ω) (t : ℝ≥0) (ht : 0 < t) (hR : (t : ℝ≥0∞) ≤ ruinTime X x D w) :
    let Z := Function.leftLim (fun u => x+X.X u w-rightLimit D u w) t
    Z = x+Function.leftLim (fun u => X.X u w) t-D t w ∧ 0 ≤ Z := by
  let d := fun u => D u w
  have hd : Monotone d := hD.2.1 w
  have hL (s : ℝ≥0) : rightLimit D s w=Function.rightLim d s := by
    rw [hd.rightLim_eq_sInf]
    change sInf (range (fun v : Ioi s => d v)) = sInf (d '' Ioi s)
    rw [Set.image_eq_range]
  have hDt : Tendsto d (𝓝[<] t) (𝓝 (D t w)) :=
    (hD.2.2.1 w t).tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hRl : Tendsto (fun u => rightLimit D u w) (𝓝[<] t) (𝓝 (D t w)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hDt tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall (fun u => (hL u).symm ▸ hd.le_rightLim le_rfl)
    · filter_upwards [self_mem_nhdsWithin (s := Iio t) (a := t)] with u hu
      exact (hL u).symm ▸ hd.rightLim_le hu
  let l := Function.leftLim (fun u => X.X u w) t
  have hX : Tendsto (fun u => X.X u w) (𝓝[<] t) (𝓝 l) :=
    tendsto_leftLim_of_tendsto (X.leftLim w t ht)
  have hZ : Tendsto (fun u => x+X.X u w-rightLimit D u w) (𝓝[<] t) (𝓝 (x+l-D t w)) :=
    ((tendsto_const_nhds (x := x)).add hX).sub hRl
  have hPre : Tendsto (fun u => riskProcess X x D u w) (𝓝[<] t) (𝓝 (x+l-D t w)) :=
    ((tendsto_const_nhds (x := x)).add hX).sub hDt
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have H := tendsto_nhds_unique (tendsto_leftLim_of_tendsto ⟨_,hZ⟩) hZ
  refine ⟨H,?_⟩
  rw [H]
  exact LoeffenRenaud2010.Bridges.left_reserve_nonnegative_before_original_ruin X x D w t (x+l-D t w) ht hPre hR
