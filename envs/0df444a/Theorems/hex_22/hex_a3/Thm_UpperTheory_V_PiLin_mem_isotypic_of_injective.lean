-- Prove2me | Theorems.hex_22.hex_a3.Thm_UpperTheory_V_PiLin_mem_isotypic_of_injective
-- name    : UpperTheory.V.PiLin.mem_isotypic_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:21:17.753031+00:00
-- url     : https://prove2.me/theorems/22a31640-3680-4a6f-b5e9-c65d73e70156
-- title:
--   Pi Lin: mem isotypic of injective
-- statement:
--   The Pi Lin construction uses the mem isotypic of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/MemIsotypicOfInjective.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/MemIsotypicOfInjective.lean#L5-L17

import Mathlib
import Definitions.hex_a0.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_MemIsotypicOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.PiLin

theorem UpperTheory.V.PiLin.mem_isotypic_of_injective {R S Y V : Type} [Ring R] [AddCommGroup S] [Module R S] [AddCommGroup Y] [Module R Y]
    [AddCommGroup V] [Module R V] [IsSimpleModule R S] (j : Y →ₗ[R] V) (hj : Function.Injective j)
    (h : ∀ y, j y ∈ isotypicComponent R V S) : isotypicComponent R Y S = ⊤ := by sorry
