-- Prove2me | Theorems.hex_42.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adjoint_integrality
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adjoint_integrality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:31:13.437404+00:00
-- url     : https://prove2.me/theorems/429f9d8e-4c1d-5e16-a075-2c63c45ba916
-- title:
--   Trace Integrality: adjoint integrality
-- statement:
--   The Trace Integrality construction uses the adjoint integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingIntegralNormalised.lean#L35-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingIntegralNormalised.lean#L35-L156

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adjoint_integrality : AdjointIntegrality := by sorry
