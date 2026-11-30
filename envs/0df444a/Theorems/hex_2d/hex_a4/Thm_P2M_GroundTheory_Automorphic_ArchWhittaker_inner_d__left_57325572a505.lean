-- Prove2me | Theorems.hex_2d.hex_a4.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_inner_d__left_57325572a505
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_inner_d__left_57325572a505
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:25.045943+00:00
-- url     : https://prove2.me/theorems/2da497ba-0002-5e5e-be3a-afac829f0d9c
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker inner d  left 57325572a505: P2 M Ground Theory Automorphic Arch Whittaker inner d  left 57325572a505
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker inner d  left 57325572a505 construction uses the P2 M Ground Theory Automorphic Arch Whittaker inner d  left 57325572a505 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L232-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L232-L243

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_inner_d__left_57325572a505 {v w : H} (hv : IsSm σ v) (hw : IsSm σ w) (X : gl2) :
    ⟪dπ σ X v, w⟫_ℂ = -⟪v, dπ σ X w⟫_ℂ := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«inner_dπ_left» := P2M_GroundTheory_Automorphic_ArchWhittaker_inner_d__left_57325572a505
