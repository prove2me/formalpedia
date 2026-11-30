-- Prove2me | Theorems.hex_28.hex_65.Thm_UpperTheory_Esk_CommutingOperatorTraces_trace_restrict
-- name    : UpperTheory.Esk.CommutingOperatorTraces.trace_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:10:21.509664+00:00
-- url     : https://prove2.me/theorems/2865d531-7439-4fdd-b316-eaf1ddd23b5c
-- title:
--   Commuting Operator Traces: trace restrict
-- statement:
--   The Commuting Operator Traces construction uses the trace restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/RSubPowApply.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/RSubPowApply.lean#L85-L93

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a4.hex_5f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RSubPowApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CommutingOperatorTraces
open Module Module.End
variable {J V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem UpperTheory.Esk.CommutingOperatorTraces.trace_restrict (T : J → Module.End ℂ V) (hT : ∀ i j, T i * T j = T j * T i) (s : J → ℂ)
    (W : List J) (h : Set.MapsTo (W.map T).prod (E T s) (E T s)) :
    LinearMap.trace ℂ (E T s) ((W.map T).prod.restrict h) =
      (Module.finrank ℂ (E T s) : ℂ) * (W.map s).prod := by sorry
