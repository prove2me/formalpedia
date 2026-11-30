-- Prove2me | Theorems.hex_17.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_frac_db8e9ff543ff
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_frac_db8e9ff543ff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:57.517138+00:00
-- url     : https://prove2.me/theorems/17043101-f261-5537-a178-4b5b1bc1b51b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists frac db8e9ff543ff: P2 M Global Theory Companion Theory Hypotheses  Shintani exists frac db8e9ff543ff
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists frac db8e9ff543ff construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists frac db8e9ff543ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L203-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L203-L213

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_frac_db8e9ff543ff {t : ℚ} (h : 0 < t) : ∃ (m : ℕ) (s : ℚ), 0 < s ∧ s ≤ 1 ∧ t = s + m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_frac» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_frac_db8e9ff543ff
