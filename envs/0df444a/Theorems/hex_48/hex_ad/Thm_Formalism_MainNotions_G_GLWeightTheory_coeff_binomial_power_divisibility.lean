-- Prove2me | Theorems.hex_48.hex_ad.Thm_Formalism_MainNotions_G_GLWeightTheory_coeff_binomial_power_divisibility
-- name    : Formalism.MainNotions.G.GLWeightTheory.coeff_binomial_power_divisibility
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:13.410281+00:00
-- url     : https://prove2.me/theorems/48ad1d42-420d-519f-b86b-c61c998bfa8c
-- title:
--   GLWeight Theory: coeff binomial power divisibility
-- statement:
--   The GLWeight Theory construction uses the coeff binomial power divisibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L11-L29

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.coeff_binomial_power_divisibility (p P : ℕ) (hP : 0 < P) (h : ℤ[X]) (l : ℕ) : ∀ (f : ℤ[X]) (j : ℕ),
    (p : ℤ) ^ (l - j / P) ∣ (f * (X ^ P + C (p : ℤ) * h) ^ l).coeff j := by sorry
