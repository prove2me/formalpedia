-- Prove2me | Theorems.hex_00.hex_a6.Thm_Formalism_MainNotions_RadialRuleConsequences_hsInner_smul_smul
-- name    : Formalism.MainNotions.RadialRuleConsequences.hsInner_smul_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:38:36.712169+00:00
-- url     : https://prove2.me/theorems/00a6bd84-1e5f-561a-9869-e1a6004d9f61
-- title:
--   Radial Rule Consequences: hs Inner smul smul
-- statement:
--   The Radial Rule Consequences construction uses the hs Inner smul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L167-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L167-L173

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.RadialRuleConsequences.hsInner_smul_smul {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (w : ℝ) (A B : Wq →L[ℂ] Wp) :
    hsInner ((w : ℂ) • A) ((w : ℂ) • B) = ((w ^ 2 : ℝ) : ℂ) * hsInner A B := by sorry
