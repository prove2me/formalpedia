-- Prove2me | Theorems.hex_36.hex_46.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__sub_left_652ac4b1442b
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_d__sub_left_652ac4b1442b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:21.593164+00:00
-- url     : https://prove2.me/theorems/3646da7f-3bfb-55ab-bb14-e660f722544f
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker d  sub left 652ac4b1442b: P2 M Ground Theory Automorphic Arch Whittaker d  sub left 652ac4b1442b
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker d  sub left 652ac4b1442b construction uses the P2 M Ground Theory Automorphic Arch Whittaker d  sub left 652ac4b1442b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L152-L153

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_d__sub_left_652ac4b1442b (X Y : gl2) (u : H) : dπ σ (X - Y) u = dπ σ X u - dπ σ Y u := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«dπ_sub_left» := P2M_GroundTheory_Automorphic_ArchWhittaker_d__sub_left_652ac4b1442b
