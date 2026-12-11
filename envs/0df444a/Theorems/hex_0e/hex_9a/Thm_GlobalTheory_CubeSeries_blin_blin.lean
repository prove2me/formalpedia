-- Prove2me | Theorems.hex_0e.hex_9a.Thm_GlobalTheory_CubeSeries_blin_blin
-- name    : GlobalTheory.CubeSeries.blin_blin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T22:32:58.746686+00:00
-- url     : https://prove2.me/theorems/0e9af426-e5d4-5d32-8f5a-293183844a09
-- title:
--   Cube Series: blin blin
-- statement:
--   The Cube Series construction uses the blin blin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L118-L126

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

theorem GlobalTheory.CubeSeries.blin_blin [Finite K] [Finite K'] (M : K → K' → ℤ) (N : K' → K'' → ℤ) (F : MvPowerSeries (K × ρ) S) :
    blin N (blin M F) = blin (fun k j => ∑ i, M k i * N i j) F := by sorry
