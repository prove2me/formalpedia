-- Prove2me | solution 1 for Mata2024.Bridges.tripleAveragePoissonAe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:16:22.689922+00:00
-- url     : https://prove2.me/submissions/ecc0e90e-d276-4c8e-a562-b99cc7d16f45

import Theorems.hex_cb.hex_76.Thm_Mata2024_Bridges_tripleAverageLocalAEDifferentiation
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (h f : ℝ→ℝ) (b r : ℝ)
    (hh : LocallyIntegrableOn h (Ioi 0) volume)
    (hf : LocallyIntegrableOn f (Ioi 0) volume)
    (hZ : ∀ x∈Ioo 0 b, ∀ᶠ ε : ℝ in 𝓝[>]0,
      let A (g : ℝ→ℝ) (y : ℝ) := (∫ s in ε..2*ε,g (y+s))/ε
      A (A (A h)) x+r*A (A (A f)) x=0) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 b), h x+r*f x=0 := by
  let Q (g : ℝ→ℝ) (x ε : ℝ) :=
    let A (j : ℝ→ℝ) (y : ℝ) := (∫ s in ε..2*ε,j (y+s))/ε
    A (A (A g)) x
  have H := Mata2024.Bridges.tripleAverageLocalAEDifferentiation h b hh
  have F := Mata2024.Bridges.tripleAverageLocalAEDifferentiation f b hf
  filter_upwards [H,F,ae_restrict_mem measurableSet_Ioo] with x hx hx' hbx
  have hLim : Tendsto (fun ε => Q h x ε+r*Q f x ε) (𝓝[>]0) (𝓝 (h x+r*f x)) :=
    hx.add (hx'.const_mul r)
  have he : Tendsto (fun ε => Q h x ε+r*Q f x ε) (𝓝[>]0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hZ x hbx] with ε he using he.symm
  exact tendsto_nhds_unique hLim he
