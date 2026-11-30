-- Prove2me | Theorems.hex_27.hex_34.Thm_PI_LocHerm_SlopeTestRemainingChoices_mem_O_of_quad
-- name    : PI.LocHerm.SlopeTestRemainingChoices.mem_O_of_quad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:36.923002+00:00
-- url     : https://prove2.me/theorems/273412d6-a257-5865-ac8c-84a67a70112d
-- title:
--   Slope Test Remaining Choices: mem O of quad
-- statement:
--   The Slope Test Remaining Choices construction uses the mem O of quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L17-L25

import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.SlopeTestRemainingChoices
open Polynomial Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]

theorem PI.LocHerm.SlopeTestRemainingChoices.mem_O_of_quad (L : LocE F E) (z : E) (t n : 𝒪[F])
    (h : z * z - algebraMap F E t * z + algebraMap F E n = 0) : z ∈ L.O := by sorry
