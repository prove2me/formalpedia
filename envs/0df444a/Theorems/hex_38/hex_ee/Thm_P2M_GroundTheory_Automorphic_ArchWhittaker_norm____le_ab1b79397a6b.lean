-- Prove2me | Theorems.hex_38.hex_ee.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_norm____le_ab1b79397a6b
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_norm____le_ab1b79397a6b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:03:19.259119+00:00
-- url     : https://prove2.me/theorems/38eea494-c9c8-4850-a2c9-3d259336d105
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker norm    le ab1b79397a6b: P2 M Ground Theory Automorphic Arch Whittaker norm    le ab1b79397a6b
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker norm    le ab1b79397a6b construction uses the P2 M Ground Theory Automorphic Arch Whittaker norm    le ab1b79397a6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L17-L17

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
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_norm____le_ab1b79397a6b (g : FiltrationCocycleLiftCriterion) : ‖πσ σ g‖ ≤ 1 := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«norm_πσ_le» := P2M_GroundTheory_Automorphic_ArchWhittaker_norm____le_ab1b79397a6b
