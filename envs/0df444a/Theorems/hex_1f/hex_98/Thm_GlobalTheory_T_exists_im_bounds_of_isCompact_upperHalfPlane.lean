-- Prove2me | Theorems.hex_1f.hex_98.Thm_GlobalTheory_T_exists_im_bounds_of_isCompact_upperHalfPlane
-- name    : GlobalTheory.T.exists_im_bounds_of_isCompact_upperHalfPlane
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T20:35:40.807384+00:00
-- url     : https://prove2.me/theorems/1f98bdaa-1116-4480-81ae-e39f9f1a40c2
-- title:
--   T: exists im bounds of is Compact upper Half Plane
-- statement:
--   The T construction uses the exists im bounds of is Compact upper Half Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPiUpperHalfPlaneImBoundsStatement.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPiUpperHalfPlaneImBoundsStatement.lean#L12-L14

import Mathlib
import Definitions.hex_c2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPiUpperHalfPlaneImBounds
import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_dc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnHeckeEisensteinFourierTerm
import Definitions.hex_d0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPiUpperHalfPlaneImBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex
open scoped nonZeroDivisors ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.HeckeTwo
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_im_bounds_of_isCompact_upperHalfPlane : ∀ (ι : Type) [Fintype ι] (L : Set (ι → ℂ)), IsCompact L → (∀ z ∈ L, ∀ i, 0 < (z i).im) →
    ∃ c c' : ℝ, 0 < c ∧ ∀ z ∈ L, ∀ i, c ≤ (z i).im ∧ (z i).im ≤ c' := by sorry
