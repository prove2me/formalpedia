-- Prove2me | Theorems.hex_13.hex_e6.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_wsize_head
-- name    : Formalism.InvariantFactorPaths.BranchingDimensions.wsize_head
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:13:23.676136+00:00
-- url     : https://prove2.me/theorems/13e658bd-cbb0-4b87-a2d6-af1c9427d2ed
-- title:
--   Branching Dimensions: wsize head
-- statement:
--   The Branching Dimensions construction uses the wsize head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/N0LeNs.lean#L426-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/N0LeNs.lean#L426-L435

import Definitions.hex_2f.hex_c2.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementT
import Definitions.hex_6e.hex_85.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_N0LeNs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.BranchingDimensions
open Letters
variable {D : Letters} {mu : D.Stages}

theorem Formalism.InvariantFactorPaths.BranchingDimensions.wsize_head (j : ℕ) (hj : j ≤ D.k) (hH : ∀ m, m < j → ent mu (D.n0 + j) m = D.be) :
    wsize D.k (ent mu (D.n0 + j)) = (j : ℤ) * D.be + wsize (D.k - j) (stage mu (D.n0 + j)) := by sorry
