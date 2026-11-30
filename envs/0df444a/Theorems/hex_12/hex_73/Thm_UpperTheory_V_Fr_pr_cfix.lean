-- Prove2me | Theorems.hex_12.hex_73.Thm_UpperTheory_V_Fr_pr_cfix
-- name    : UpperTheory.V.Fr.pr_cfix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:55:45.664749+00:00
-- url     : https://prove2.me/theorems/1273f350-b3fa-580e-b74f-e9e33ce71f9c
-- title:
--   Fr: pr cfix
-- statement:
--   The Fr construction uses the pr cfix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PrCfix.lean#L85-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PrCfix.lean#L85-L134

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Definitions.hex_6a.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrCfix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.pr_cfix :
    ∀ (K : Type) [Field K] (n : ℕ) (x : GG n K), (2 : K) ≠ 0 → x * x = 1 → x.right = -1 → 2 * Module.finrank K (LinearMap.ker (GG.ad n K x - 1)) + n = n * n := by sorry
