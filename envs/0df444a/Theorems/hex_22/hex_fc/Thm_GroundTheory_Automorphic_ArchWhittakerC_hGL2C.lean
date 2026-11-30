-- Prove2me | Theorems.hex_22.hex_fc.Thm_GroundTheory_Automorphic_ArchWhittakerC_hGL2C
-- name    : GroundTheory.Automorphic.ArchWhittakerC.hGL2C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:03.775049+00:00
-- url     : https://prove2.me/theorems/22fc7119-f71b-5e12-adf9-dfa97d9a17a5
-- title:
--   Arch Whittaker C: h GL2 C
-- statement:
--   The Arch Whittaker C construction uses the h GL2 C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/ExpEqOfHasDerivAt.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/ExpEqOfHasDerivAt.lean#L14-L14

import Mathlib
import Definitions.hex_a2.hex_9e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix NormedSpace Complex MeasureTheory
open scoped Matrix.Norms.L2Operator

theorem GroundTheory.Automorphic.ArchWhittakerC.hGL2C : IsExpLieAlgebra GL2C gl2C := by sorry
