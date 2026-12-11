-- Prove2me | Theorems.hex_2d.hex_66.Thm_GlobalTheory_CubeSeries_linSub_eq_blin
-- name    : GlobalTheory.CubeSeries.linSub_eq_blin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T22:26:40.816389+00:00
-- url     : https://prove2.me/theorems/2d66e295-b179-55f8-b54a-0150a0cd119e
-- title:
--   Cube Series: lin Sub eq blin
-- statement:
--   The Cube Series construction uses the lin Sub eq blin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L128-L133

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
variable {S : Type} [CommRing S] {ρ : Type} [Finite ρ]
variable {K K' K'' : Type} [Fintype K'] [Fintype K'']

theorem GlobalTheory.CubeSeries.linSub_eq_blin [Finite K] [DecidableEq K'] (a : K → Finset K') (F : MvPowerSeries (K × ρ) S) :
    linSub a F = blin (fun k i => if i ∈ a k then 1 else 0) F := by sorry
