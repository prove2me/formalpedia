-- Prove2me | Theorems.hex_28.hex_2e.Thm_UpperTheory_Small_inertia_q
-- name    : UpperTheory.Small.inertia_q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:21:59.845537+00:00
-- url     : https://prove2.me/theorems/282ef044-8b74-5a99-aa77-a4a415c84cc0
-- title:
--   Small: inertia q
-- statement:
--   The Small construction uses the inertia q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ImageMemOfGens.lean#L50-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ImageMemOfGens.lean#L50-L125

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Theorems.hex_e5.hex_ff.Thm_Formalism_HC_D7_inertia_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Small
open Formalism.BasicNotions NumberField IsDedekindDomain Ideal UpperTheory.InertGen
open scoped Pointwise
variable {R : Ranks} (H : Host R)

theorem UpperTheory.Small.inertia_q : ∃ g : R.GG, g ≠ 1 ∧ ∀ (P : Ideal (𝓞 H.E)) [P.IsPrime] [P.LiesOver (span {(H.q : ℤ)})]
    (σ : H.E ≃ₐ[ℚ] H.E), (∀ x : 𝓞 H.E, σ • x - x ∈ P) ↔ (H.gal σ = 1 ∨ H.gal σ = g) := by sorry
