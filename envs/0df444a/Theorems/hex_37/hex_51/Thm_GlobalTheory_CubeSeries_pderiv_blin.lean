-- Prove2me | Theorems.hex_37.hex_51.Thm_GlobalTheory_CubeSeries_pderiv_blin
-- name    : GlobalTheory.CubeSeries.pderiv_blin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T22:27:18.601767+00:00
-- url     : https://prove2.me/theorems/375145cd-bf49-5619-8f3f-19e2f4f17053
-- title:
--   Cube Series: pderiv blin
-- statement:
--   The Cube Series construction uses the pderiv blin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L144-L154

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
variable {S : Type} [CommRing S] {ρ : Type} [Fintype ρ] [DecidableEq ρ]
variable {K K' : Type} [Fintype K] [Fintype K'] [DecidableEq K']

theorem GlobalTheory.CubeSeries.pderiv_blin (M : K → K' → ℤ) (F : MvPowerSeries (K × ρ) S) (j : K') (r : ρ) :
    pderiv S (j, r) (blin M F) = ∑ k, M k j • blin M (pderiv S (k, r) F) := by sorry
