-- Prove2me | Theorems.hex_02.hex_d6.Thm_Formalism_EigenvalueLevelCeiling_primitive_line
-- name    : Formalism.EigenvalueLevelCeiling.primitive_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:26:47.211243+00:00
-- url     : https://prove2.me/theorems/02d6e274-89dc-51d5-b0fd-4f87671c75dc
-- title:
--   Eigenvalue Level Ceiling: primitive line
-- statement:
--   The Eigenvalue Level Ceiling construction uses the primitive line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/GlobalBoundRefinements.lean#L433-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/GlobalBoundRefinements.lean#L433-L445

import Definitions.hex_37.hex_c1.Def_Formalism_MirabolicMackeyTheory_LocalConditionsWeighted
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_1c.hex_f4.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsGlobalForm
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_45.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_GlobalBoundRefinements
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
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues

theorem Formalism.EigenvalueLevelCeiling.primitive_line : PrimitiveLine := by sorry
