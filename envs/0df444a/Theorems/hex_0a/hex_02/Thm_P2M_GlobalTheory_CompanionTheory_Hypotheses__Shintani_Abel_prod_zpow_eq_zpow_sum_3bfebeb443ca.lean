-- Prove2me | Theorems.hex_0a.hex_02.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_prod_zpow_eq_zpow_sum_3bfebeb443ca
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_prod_zpow_eq_zpow_sum_3bfebeb443ca
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:41.840138+00:00
-- url     : https://prove2.me/theorems/0a02ed0e-2d29-5f89-a37d-5a85e83d7bb8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel prod zpow eq zpow sum 3bfebeb443ca: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel prod zpow eq zpow sum 3bfebeb443ca
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel prod zpow eq zpow sum 3bfebeb443ca construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel prod zpow eq zpow sum 3bfebeb443ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L76-L82

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_77.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBound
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_prod_zpow_eq_zpow_sum_3bfebeb443ca {ι : Type} (E : ℝ) (hE : E ≠ 0) (S : Finset ι) (f : ι → ℤ) :
    ∏ j ∈ S, E ^ f j = E ^ ∑ j ∈ S, f j := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«prod_zpow_eq_zpow_sum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_prod_zpow_eq_zpow_sum_3bfebeb443ca
