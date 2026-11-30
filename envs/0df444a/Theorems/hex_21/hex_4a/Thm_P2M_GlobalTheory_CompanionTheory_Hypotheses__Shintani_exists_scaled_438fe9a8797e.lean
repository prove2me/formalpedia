-- Prove2me | Theorems.hex_21.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_scaled_438fe9a8797e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_scaled_438fe9a8797e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:09:38.153323+00:00
-- url     : https://prove2.me/theorems/214a9370-a5e8-5441-ba77-af1f16a747dd
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists scaled 438fe9a8797e: P2 M Global Theory Companion Theory Hypotheses  Shintani exists scaled 438fe9a8797e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists scaled 438fe9a8797e construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists scaled 438fe9a8797e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L142-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L142-L158

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_scaled_438fe9a8797e {𝔪 : Ideal (𝓞 F)} (h𝔪 : 𝔪 ≠ ⊥) {ι : Type} [Fintype ι] (r : ι → ℕ) (v : ∀ c, Fin (r c) → F) :
    ∃ (N : ℕ) (w : ∀ c, Fin (r c) → 𝓞 F), 0 < N ∧ ∀ c i, w c i ∈ 𝔪 ∧ (w c i : F) = (N : F) * v c i := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_scaled» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_scaled_438fe9a8797e
