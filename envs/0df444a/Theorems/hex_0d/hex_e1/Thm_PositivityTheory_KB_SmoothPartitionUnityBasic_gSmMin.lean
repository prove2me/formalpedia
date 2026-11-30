-- Prove2me | Theorems.hex_0d.hex_e1.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_gSmMin
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.gSmMin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:19:25.723435+00:00
-- url     : https://prove2.me/theorems/0de17132-9d80-53be-851c-68f8e0895b00
-- title:
--   Smooth Partition Unity Basic: g Sm Min
-- statement:
--   The Smooth Partition Unity Basic construction uses the g Sm Min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GSmMin.lean#L443-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GSmMin.lean#L443-L462

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_ef.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GSmMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic
open SmoothMinimalSupport

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.gSmMin : GSmMin := by sorry
