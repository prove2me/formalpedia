-- Prove2me | Theorems.hex_18.hex_7f.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_eq_zero_deriv
-- name    : GroundTheory.Automorphic.ArchWhittaker.Wt_eq_zero_deriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:21.769656+00:00
-- url     : https://prove2.me/theorems/187f06b7-fa51-5696-ab11-b2b298dcf52d
-- title:
--   Arch Whittaker: Wt eq zero deriv
-- statement:
--   The Arch Whittaker construction uses the Wt eq zero deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L74-L80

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

theorem GroundTheory.Automorphic.ArchWhittaker.Wt_eq_zero_deriv {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
    (hl : hGL2.IsSmoothContinuous (πσ σ) l) {u : H} (hu : IsSm σ u) (h0 : ∀ t, Wt σ l u t = 0)
    (t : ℝ) : Wt σ l (dπ σ lH u) t = 0 := by sorry
