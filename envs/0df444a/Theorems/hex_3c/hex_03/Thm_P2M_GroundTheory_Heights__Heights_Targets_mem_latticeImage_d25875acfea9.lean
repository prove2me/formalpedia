-- Prove2me | Theorems.hex_3c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Targets_mem_latticeImage_d25875acfea9
-- name    : P2M_GroundTheory_Heights__Heights_Targets_mem_latticeImage_d25875acfea9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:32.788966+00:00
-- url     : https://prove2.me/theorems/3c03db1c-fe29-514f-b9f9-cb1d4f842ebc
-- title:
--   P2 M Ground Theory Heights  Heights Targets mem lattice Image d25875acfea9: P2 M Ground Theory Heights  Heights Targets mem lattice Image d25875acfea9
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets mem lattice Image d25875acfea9 construction uses the P2 M Ground Theory Heights  Heights Targets mem lattice Image d25875acfea9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsLatticeImageZLattice.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsLatticeImageZLattice.lean#L12-L15

import Mathlib
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_49.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeImageZLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.mixedEmbedding

theorem P2M_GroundTheory_Heights__Heights_Targets_mem_latticeImage_d25875acfea9 {F : Type*} [Field F] (L : AddSubgroup F) (y : mixedSpace F) :
    y ∈ latticeImage F L ↔ ∃ x ∈ L, mixedEmbedding F x = y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«mem_latticeImage» := P2M_GroundTheory_Heights__Heights_Targets_mem_latticeImage_d25875acfea9
