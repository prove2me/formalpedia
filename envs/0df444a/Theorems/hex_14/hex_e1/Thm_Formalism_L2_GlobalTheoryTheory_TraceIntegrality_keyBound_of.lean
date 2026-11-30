-- Prove2me | Theorems.hex_14.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_keyBound_of
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.keyBound_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:04.997993+00:00
-- url     : https://prove2.me/theorems/14e1997e-cf4b-538f-bace-ac837d23dbc6
-- title:
--   Trace Integrality: key Bound of
-- statement:
--   The Trace Integrality construction uses the key Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsGram.lean#L43-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsGram.lean#L43-L99

import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
import Definitions.hex_04.hex_58.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FibreCardinalityOfModuliMap
import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.keyBound_of (S : HSpace E) (q : ℕ) (ρ B2 : ℝ) (hρ : 0 ≤ ρ) (hB2 : 0 ≤ B2)
    (hS : ShortFrame S q ρ) (hCS : CSAt S) (hC : CoordCount S q ρ B2) :
    KeyBound S q ((S.rank : ℝ) ^ 2 * (Module.finrank ℚ E : ℝ) * Real.log (2 * ρ + 1) + B2) := by sorry
