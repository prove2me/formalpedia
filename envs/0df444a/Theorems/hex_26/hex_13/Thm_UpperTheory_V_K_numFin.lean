-- Prove2me | Theorems.hex_26.hex_13.Thm_UpperTheory_V_K_numFin
-- name    : UpperTheory.V.K.numFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:03:09.656158+00:00
-- url     : https://prove2.me/theorems/26139eb8-11c6-52e9-8ea8-b8295a4f32d3
-- title:
--   K: num Fin
-- statement:
--   The K construction uses the num Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/NumFin.lean#L5-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/NumFin.lean#L5-L69

import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Definitions.hex_2e.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.K

theorem UpperTheory.V.K.numFin :
    ∀ C : ℝ, ∃ CK : ℝ, 0 < CK ∧ ∀ e n D : ℕ, 1 ≤ e → 1 ≤ n → 1 ≤ D → 4 * (n : ℝ) * Real.log (2 * (D : ℝ)) * ((2 * (e : ℝ)) * (2 * (e : ℝ) + 3)) * Real.log ((n : ℝ) + 1) + kBound C e n D ≤ kBound CK e n D := by sorry
