-- Prove2me | solution 1 for GlobalTheory.CubeSeries.blinHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T04:58:04.579508+00:00
-- url     : https://prove2.me/submissions/2125b25f-0106-4f43-8c75-13cf10ea84a9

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
namespace GlobalTheory.CubeSeries
theorem _root_.solution [Finite K] (M : K → K' → ℤ) (F : MvPowerSeries (K × ρ) S) :
    blinHom M F = blin M F := by
  rw [blinHom, coe_substAlgHom]; rfl
end GlobalTheory.CubeSeries
