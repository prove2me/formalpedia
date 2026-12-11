-- Prove2me | solution 1 for GlobalTheory.CubeSeries.block_substitution_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:40:38.670038+00:00
-- url     : https://prove2.me/submissions/0eee88d4-fe72-43ef-a3bd-95eb7efab77b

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
theorem solution (n : ℤ) (h : MvPowerSeries ρ S) : blin1 v (n • h) = n • blin1 v h := by
  unfold blin1
  have h1 := MvPowerSeries.substAlgHom_apply (R := S) (S := S) (hasSubst_blin1V v) h
  have h2 := MvPowerSeries.substAlgHom_apply (R := S) (S := S) (hasSubst_blin1V v) (n • h)
  rw [← h1, ← h2]; exact map_zsmul _ n _
