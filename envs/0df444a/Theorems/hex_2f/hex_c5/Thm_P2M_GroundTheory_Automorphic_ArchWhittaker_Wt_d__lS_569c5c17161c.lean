-- Prove2me | Theorems.hex_2f.hex_c5.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lS_569c5c17161c
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lS_569c5c17161c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:29.348026+00:00
-- url     : https://prove2.me/theorems/2fc51c98-7c7f-514a-98b8-6ea213698a74
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker Wt d  l S 569c5c17161c: P2 M Ground Theory Automorphic Arch Whittaker Wt d  l S 569c5c17161c
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker Wt d  l S 569c5c17161c construction uses the P2 M Ground Theory Automorphic Arch Whittaker Wt d  l S 569c5c17161c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L273-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L273-L279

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
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
variable (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {β : ℂ} (hψ : HasDerivAt ψ β 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lS_569c5c17161c {k : ℤ} {u : H} (hu : IsSm σ u) (hk : u ∈ weightSpace σ k) (t : ℝ) :
    Wt σ l (dπ σ lS u) t = (2 * β * Real.exp (2 * t) - (k : ℂ) * I) * Wt σ l u t := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«Wt_dπ_lS» := P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lS_569c5c17161c
