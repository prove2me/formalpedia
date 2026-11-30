-- Prove2me | Theorems.hex_05.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_sub_left
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_sub_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:20.992406+00:00
-- url     : https://prove2.me/theorems/05ac8b2b-122a-544a-8cef-5a22a7a720fd
-- title:
--   Trace Integrality: fock F sub left
-- statement:
--   The Trace Integrality construction uses the fock F sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L135-L139

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_sub_left {κ : Type} (f g h : MvPolynomial κ ℂ) : fockF (f - g) h = fockF f h - fockF g h := by sorry
