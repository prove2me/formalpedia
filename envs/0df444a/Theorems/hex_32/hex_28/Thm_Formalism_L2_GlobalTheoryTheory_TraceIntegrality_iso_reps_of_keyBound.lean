-- Prove2me | Theorems.hex_32.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_iso_reps_of_keyBound
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.iso_reps_of_keyBound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:07.312986+00:00
-- url     : https://prove2.me/theorems/32288095-084a-5931-b156-e9e0a8e66430
-- title:
--   Trace Integrality: iso reps of key Bound
-- statement:
--   The Trace Integrality construction uses the iso reps of key Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsKey.lean#L59-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsKey.lean#L59-L79

import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.iso_reps_of_keyBound (S : HSpace E) (q : ℕ) (B : ℝ) (hK : KeyBound S q B) {ι : Type} [Fintype ι]
    (L : ι → Submodule (𝓞 E) S.V) (hL : ∀ c, Submodule.IsLattice E (L c) ∧ LatT S q (L c)) :
    ∃ R : Finset ι, (∀ c, ∃ r ∈ R, IsoLat S (L c) (L r)) ∧ Real.log R.card ≤ B := by sorry
