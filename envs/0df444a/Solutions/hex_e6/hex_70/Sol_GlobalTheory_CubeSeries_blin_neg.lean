-- Prove2me | solution 1 for GlobalTheory.CubeSeries.blin_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:24:48.299802+00:00
-- url     : https://prove2.me/submissions/e2f0f56d-c4b7-4641-ad32-f6ede81c454d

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
theorem solution (F : MvPowerSeries (K × ρ) S) : blin M (-F) = -blin M F := by
  unfold blin
  have h := MvPowerSeries.substAlgHom_apply (R := S) (S := S) (hasSubst_blinV M) F
  have h2 := MvPowerSeries.substAlgHom_apply (R := S) (S := S) (hasSubst_blinV M) (-F)
  rw [← h, ← h2]; exact map_neg _ F
