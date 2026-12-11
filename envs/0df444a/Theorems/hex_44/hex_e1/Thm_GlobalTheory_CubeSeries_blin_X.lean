-- Prove2me | Theorems.hex_44.hex_e1.Thm_GlobalTheory_CubeSeries_blin_X
-- name    : GlobalTheory.CubeSeries.blin_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T22:24:36.663191+00:00
-- url     : https://prove2.me/theorems/44e13b83-718f-5c82-99af-75c5e5792aec
-- title:
--   Cube Series: blin X
-- statement:
--   The Cube Series construction uses the blin X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L114-L116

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

theorem GlobalTheory.CubeSeries.blin_X [Finite K'] (N : K' → K'' → ℤ) (k : K') (r : ρ) :
    blin N (X (k, r) : MvPowerSeries (K' × ρ) S) = ∑ j, N k j • X (j, r) := by sorry
