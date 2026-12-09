-- Prove2me | solution 1 for Noba2021.Bridges.uniformTimeGridEndpointLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:40:31.145909+00:00
-- url     : https://prove2.me/submissions/e0ba2a11-ce46-48c3-8573-c6d3dd9ac160

import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (T s : ℝ) (hT : 0<T) (hs : s∈Ioc (0:ℝ) T) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
    Tendsto (fun n => (k n:ℝ)*δ n) atTop (𝓝[<] s) ∧
      Tendsto (fun n => ((k n:ℝ)+1)*δ n) atTop (𝓝[Ici s] s) := by
  dsimp only
  let δ (n : ℕ) := T/((n:ℝ)+1)
  let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
  let α (n : ℕ) := (k n:ℝ)*δ n
  let β (n : ℕ) := ((k n:ℝ)+1)*δ n
  have H (n : ℕ) : α n < s ∧ s ≤ β n :=
    (Noba2021.Bridges.uniformTimeGridCell T s hT hs n).2.1
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hDiff (n : ℕ) : β n=α n+δ n := by unfold α β; ring
  have hLo (n : ℕ) : s-δ n ≤ α n := by linarith [(H n).2,hDiff n]
  have hHi (n : ℕ) : β n ≤ s + δ n := by linarith [(H n).1,hDiff n]
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hLo (fun n => (H n).1.le),
      Eventually.of_forall (fun n => (H n).1)⟩
    have Hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    simpa only [sub_zero] using Hs.sub hδ
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (H n).2) hHi,
      Eventually.of_forall (fun n => (H n).2)⟩
    have Hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    simpa only [add_zero] using Hs.add hδ
