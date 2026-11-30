-- Prove2me | Theorems.hex_2b.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_sizeE_zpow_le_prod_inv_sq_c13c3fa54b8c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_sizeE_zpow_le_prod_inv_sq_c13c3fa54b8c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:50.16813+00:00
-- url     : https://prove2.me/theorems/2bc2b161-c9bd-599b-96c2-8af4fcb8d9a6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel size E zpow le prod inv sq c13c3fa54b8c: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel size E zpow le prod inv sq c13c3fa5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel size E zpow le prod inv sq c13c3fa54b8c construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel size E zpow le prod inv sq c13c3fa54b8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SizePowerLeInverseSquareProduct.lean#L9-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SizePowerLeInverseSquareProduct.lean#L9-L76

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_cb.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SizePowerLeInverseSquareProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_sizeE_zpow_le_prod_inv_sq_c13c3fa54b8c (r n B N : ℕ) (cs : List (Fin r)) (m : Fin r → ℕ)
    (hN : n * B + 2 ≤ N) (hc : ∀ i, cs.count i = N ∨ m i = 0) :
    sizeE (fun i => (m i : ℝ)) ^ ((n : ℤ) * (B : ℤ) - (cs.length : ℤ)) ≤
      ∏ i, ((1 + (m i : ℝ)) ^ 2)⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«sizeE_zpow_le_prod_inv_sq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_sizeE_zpow_le_prod_inv_sq_c13c3fa54b8c
