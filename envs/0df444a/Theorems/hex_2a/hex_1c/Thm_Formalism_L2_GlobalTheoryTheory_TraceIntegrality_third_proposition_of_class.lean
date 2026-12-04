-- Prove2me | Theorems.hex_2a.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_third_proposition_of_class
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.third_proposition_of_class
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:38.909126+00:00
-- url     : https://prove2.me/theorems/2a1c0d7e-9d35-5dc3-8121-63f362bb0fdb
-- title:
--   Trace Integrality: third proposition of class
-- statement:
--   The Trace Integrality construction uses the third proposition of class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdPropositionOfClass.lean#L206-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdPropositionOfClass.lean#L206-L207

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdPropositionOfClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.third_proposition_of_class (h : ∀ D, SlopeMaxClass D) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ConclusionF6 Fm := by sorry
