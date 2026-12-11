-- Prove2me | solution 1 for GlobalTheory.CubeSeries.blin_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:49:09.262405+00:00
-- url     : https://prove2.me/submissions/73389e44-09d1-49c2-853c-ef647e615472

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalLogEqSumOfMultiplicativeParam
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPderivOfBlinKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CubeSeries
open MvPowerSeries GlobalTheory.RayHoriz.CubeNorm
variable {S : Type} [CommRing S] {ρ : Type}
variable {K K' K'' : Type} [Fintype K'] [Fintype K'']
variable [Finite ρ]
variable [Finite K] (M : K → K' → ℤ) (v : K' → ℤ)
theorem solution {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (K × ρ) S) :
    blin M (∑ i ∈ s, F i) = ∑ i ∈ s, blin M (F i) := by
  unfold blin
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_blinV (S := S) (ρ := ρ) M)]
  simp only [map_sum]
