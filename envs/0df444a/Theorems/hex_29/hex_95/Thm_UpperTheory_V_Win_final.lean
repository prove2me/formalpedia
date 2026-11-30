-- Prove2me | Theorems.hex_29.hex_95.Thm_UpperTheory_V_Win_final
-- name    : UpperTheory.V.Win.final
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:57.858161+00:00
-- url     : https://prove2.me/theorems/2995c92c-ad39-5a81-a464-716ec42eb394
-- title:
--   Win: final
-- statement:
--   The Win construction uses the final property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Final.lean#L6-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Final.lean#L6-L68

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_e3.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Final
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.final :
    ∀ Ct eps C : ℝ, 0 < eps → ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x ≥ x0, x ^ Ct * ptBound C eps x ≤ Real.exp (x ^ (4 * eps / 5)) := by sorry
