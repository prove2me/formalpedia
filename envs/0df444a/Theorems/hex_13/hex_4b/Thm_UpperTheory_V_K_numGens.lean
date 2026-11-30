-- Prove2me | Theorems.hex_13.hex_4b.Thm_UpperTheory_V_K_numGens
-- name    : UpperTheory.V.K.numGens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:02:04.410856+00:00
-- url     : https://prove2.me/theorems/134b19a0-cacd-5b3a-9a4b-7c509d57a657
-- title:
--   K: num Gens
-- statement:
--   The K construction uses the num Gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/NumGens.lean#L6-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/NumGens.lean#L6-L45

import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Definitions.hex_1d.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassC
import Definitions.hex_b4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.K

theorem UpperTheory.V.K.numGens :
    ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L] (a : ℕ), a ≤ classNumber L * l ^ Module.finrank ℚ L → Real.log a ≤ 4 * (Module.finrank ℚ L : ℝ) * Real.log (2 * ((discr L).natAbs : ℝ)) * Real.log l := by sorry
