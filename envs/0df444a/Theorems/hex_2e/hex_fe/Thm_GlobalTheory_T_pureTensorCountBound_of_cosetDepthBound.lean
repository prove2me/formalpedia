-- Prove2me | Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_pureTensorCountBound_of_cosetDepthBound
-- name    : GlobalTheory.T.pureTensorCountBound_of_cosetDepthBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:24:28.871229+00:00
-- url     : https://prove2.me/theorems/2efe9154-4424-5be8-9f51-bc7fc1b34fa4
-- title:
--   T: pure Tensor Count Bound of coset Depth Bound
-- statement:
--   The T construction uses the pure Tensor Count Bound of coset Depth Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorCountBoundOfCosetDepthBound.lean#L392-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorCountBoundOfCosetDepthBound.lean#L392-L445

import Mathlib
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfCountAtOf
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3d.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGenB
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_e4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorCountBoundOfCosetDepthBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumCount GlobalTheory.SumSize
open GlobalTheory.SumCount.Pure Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.RowTest NumberField IsDedekindDomain

theorem GlobalTheory.T.pureTensorCountBound_of_cosetDepthBound : GlobalTheory.SumSize.DepthK → GlobalTheory.SumCount.PureK := by sorry
