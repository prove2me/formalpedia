-- Prove2me | Theorems.hex_43.hex_fb.Thm_UpperTheory_Reformulated_B_Yra2_main
-- name    : UpperTheory.Reformulated.B.Yra2.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:31.286045+00:00
-- url     : https://prove2.me/theorems/43fb9db9-a3a9-500f-b522-7e7e480ab6bf
-- title:
--   Yra2: main
-- statement:
--   The Yra2 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailBis.lean#L3-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailBis.lean#L3-L20

import Mathlib
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yra2.main :
    ∀ (j : ℤ),
      ∫ (x : ℝ) in (0 : ℝ)..(1 : ℝ), Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑j : ℂ) * (↑x : ℂ)) =
        if j = (0 : ℤ) then (1 : ℂ) else (0 : ℂ) := by sorry
