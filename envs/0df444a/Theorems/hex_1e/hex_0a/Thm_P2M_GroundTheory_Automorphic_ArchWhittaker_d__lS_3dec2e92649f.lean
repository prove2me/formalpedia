-- Prove2me | Theorems.hex_1e.hex_0a.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__lS_3dec2e92649f
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_d__lS_3dec2e92649f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:22.097227+00:00
-- url     : https://prove2.me/theorems/1e0a215e-9331-532f-8cf6-b65b84b5be77
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker d  l S 3dec2e92649f: P2 M Ground Theory Automorphic Arch Whittaker d  l S 3dec2e92649f
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker d  l S 3dec2e92649f construction uses the P2 M Ground Theory Automorphic Arch Whittaker d  l S 3dec2e92649f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L173-L174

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_d__lS_3dec2e92649f (u : H) : dπ σ lS u = (2 : ℝ) • dπ σ lE u - dπ σ lW u := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«dπ_lS» := P2M_GroundTheory_Automorphic_ArchWhittaker_d__lS_3dec2e92649f
