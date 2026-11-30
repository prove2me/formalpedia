-- Prove2me | Theorems.hex_10.hex_c6.Thm_KStar_Consta_Params_Unif_mono
-- name    : KStar.Consta.Params.Unif.mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:47:47.127723+00:00
-- url     : https://prove2.me/theorems/10c681b2-f22d-4bc6-a0d4-84580d4de2b7
-- title:
--   Unif: mono
-- statement:
--   The Unif construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/ExplicitConstants/UniformIffAboveThreshold.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/ExplicitConstants/UniformIffAboveThreshold.lean#L76-L78

import Mathlib
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_UniformIffAboveThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Set
open KStar KStar.Consta
open KStar.Consta.Params
variable (P : Params)

theorem KStar.Consta.Params.Unif.mono {P : Params} {p r : ℝ → ℝ → Prop} (hp : P.Unif p)
    (h : ∀ X x, x ∈ Icc (P.Y X) X → p X x → r X x) : P.Unif r := by sorry
