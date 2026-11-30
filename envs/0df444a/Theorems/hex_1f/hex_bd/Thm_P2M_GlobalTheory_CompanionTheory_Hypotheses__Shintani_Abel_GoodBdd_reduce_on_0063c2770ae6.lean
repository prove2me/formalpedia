-- Prove2me | Theorems.hex_1f.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_reduce_on_0063c2770ae6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_reduce_on_0063c2770ae6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:07:24.999162+00:00
-- url     : https://prove2.me/theorems/1fbd6770-4100-5e68-96e8-d2db0aa10157
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd reduce on 0063c2770ae6: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd reduce on 0063c2770ae6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd reduce on 0063c2770ae6 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd reduce on 0063c2770ae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PeriodicWeightBounded.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PeriodicWeightBounded.lean#L16-L31

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_5e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.GoodBdd

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_reduce_on_0063c2770ae6 {r l : ℕ} {v : (Fin r → ℕ) → ℚ}
    (hv : ∀ i, ∀ m, v (m + (Pi.single i l : Fin r → ℕ)) = v m) (s : Finset (Fin r))
    (m : Fin r → ℕ) : v m = v (fun i => if i ∈ s then m i % l else m i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«GoodBdd».«reduce_on» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_reduce_on_0063c2770ae6
