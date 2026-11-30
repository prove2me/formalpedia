-- Prove2me | Theorems.hex_0b.hex_60.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Ring_eq_zero_of_pow_dvd
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.eq_zero_of_pow_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:11:02.846798+00:00
-- url     : https://prove2.me/theorems/0b605bd7-455b-46d9-9113-15165c927aff
-- title:
--   Ring: eq zero of pow dvd
-- statement:
--   The Ring construction uses the eq zero of pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqZeroOfPowDvd.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqZeroOfPowDvd.lean#L65-L76

import Mathlib
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.eq_zero_of_pow_dvd (r : K[X]) (cs : Finset K) (b : ℕ)
    (h : ∀ c ∈ cs, (Polynomial.X - Polynomial.C c) ^ b ∣ r) (hdeg : r.natDegree < cs.card * b) : r = 0 := by sorry
