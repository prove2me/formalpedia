-- Prove2me | Theorems.hex_18.hex_94.Thm_GroundTheory_Automorphic_Sobolev_prod_inner_mdir_rev
-- name    : GroundTheory.Automorphic.Sobolev.prod_inner_mdir_rev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:41.625453+00:00
-- url     : https://prove2.me/theorems/18940e64-ccac-51bc-8541-b27b43d26f04
-- title:
--   Sobolev: prod inner mdir rev
-- statement:
--   The Sobolev construction uses the prod inner mdir rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L102-L105

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.prod_inner_mdir_rev (α : Fin n → ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∏ j, inner ℝ ξ ((mdir α ∘ Fin.rev) j) = mpow α ξ := by sorry
