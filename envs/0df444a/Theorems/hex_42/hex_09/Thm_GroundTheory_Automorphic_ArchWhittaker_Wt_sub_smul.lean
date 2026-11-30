-- Prove2me | Theorems.hex_42.hex_09.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_sub_smul
-- name    : GroundTheory.Automorphic.ArchWhittaker.Wt_sub_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:34.016911+00:00
-- url     : https://prove2.me/theorems/42094409-3589-4a4d-82b8-473bb4548b78
-- title:
--   Arch Whittaker: Wt sub smul
-- statement:
--   The Arch Whittaker construction uses the Wt sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L221-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L221-L223

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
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

theorem GroundTheory.Automorphic.ArchWhittaker.Wt_sub_smul {l₁ l₂ : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ} {u : H} (hu : IsSm σ u) (c : ℂ)
    (t : ℝ) : Wt σ (l₁ - c • l₂) u t = Wt σ l₁ u t - c * Wt σ l₂ u t := by sorry
