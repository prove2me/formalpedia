-- Prove2me | Theorems.hex_07.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mulDual_eq_nsmul
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mulDual_eq_nsmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:22.195878+00:00
-- url     : https://prove2.me/theorems/07f8b8f4-e537-5678-9904-6bd42e0b2b2f
-- title:
--   Trace Integrality: mul Dual eq nsmul
-- statement:
--   The Trace Integrality construction uses the mul Dual eq nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L13-L18

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mulDual_eq_nsmul (S : HSpace E) (M : ℕ) (L : Submodule (𝓞 E) S.V) :
    mulDual S M L = (dualSub S L).map (nsmulAddMonoidHom (α := S.V) M) := by sorry
