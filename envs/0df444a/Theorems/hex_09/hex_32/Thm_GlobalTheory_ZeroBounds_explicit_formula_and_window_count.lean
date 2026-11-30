-- Prove2me | Theorems.hex_09.hex_32.Thm_GlobalTheory_ZeroBounds_explicit_formula_and_window_count
-- name    : GlobalTheory.ZeroBounds.explicit_formula_and_window_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:35.042231+00:00
-- url     : https://prove2.me/theorems/09329437-9adc-58bd-97c0-04ab9cece608
-- title:
--   Zero Bounds: explicit formula and window count
-- statement:
--   The Zero Bounds construction uses the explicit formula and window count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaAndWindowCount.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaAndWindowCount.lean#L9-L13

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_f5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinsumMemLeOfSubset
import Definitions.hex_9e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedExplicitFormula
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaAndWindowCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.ZeroBounds

theorem GlobalTheory.ZeroBounds.explicit_formula_and_window_count :
    (∃ C : ℝ, 0 < C ∧ ∀ D : D7, adm7 D C) ∧ ∃ C : ℝ, 0 < C ∧ ∀ D : D7, adm11 D C := by sorry
