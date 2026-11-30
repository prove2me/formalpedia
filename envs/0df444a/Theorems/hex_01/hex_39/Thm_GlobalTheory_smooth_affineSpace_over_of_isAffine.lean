-- Prove2me | Theorems.hex_01.hex_39.Thm_GlobalTheory_smooth_affineSpace_over_of_isAffine
-- name    : GlobalTheory.smooth_affineSpace_over_of_isAffine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:25.400799+00:00
-- url     : https://prove2.me/theorems/0139287c-6f22-52ee-bc60-ef268b06b52c
-- title:
--   Global Theory: smooth affine Space over of is Affine
-- statement:
--   The Global Theory construction uses the smooth affine Space over of is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormal.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormal.lean#L7-L17

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.smooth_affineSpace_over_of_isAffine (S : Scheme.{0}) [IsAffine S] (ι : Type) [Finite ι] :
    Smooth (𝔸(ι; S) ↘ S) := by sorry
