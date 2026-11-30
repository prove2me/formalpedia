-- Prove2me | Theorems.hex_10.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_add_single_0c9c9a492dc5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_add_single_0c9c9a492dc5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:25:27.230251+00:00
-- url     : https://prove2.me/theorems/104068f3-bb75-50ad-9f3c-1a494e776e0b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update add single 0c9c9a492dc5: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update add singl
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update add single 0c9c9a492dc5 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update add single 0c9c9a492dc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L15-L21

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_dd.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelSummationByPartsWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.StepIdentity
variable {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_add_single_0c9c9a492dc5 (i : Fin r) (m : Fin r → ℕ) (n k : ℕ) :
    Function.update (m + (Pi.single i n : Fin r → ℕ)) i k = Function.update m i k := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«StepIdentity».«update_add_single» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_add_single_0c9c9a492dc5
