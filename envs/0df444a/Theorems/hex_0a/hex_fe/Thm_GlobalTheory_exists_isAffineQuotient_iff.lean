-- Prove2me | Theorems.hex_0a.hex_fe.Thm_GlobalTheory_exists_isAffineQuotient_iff
-- name    : GlobalTheory.exists_isAffineQuotient_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:35:26.919768+00:00
-- url     : https://prove2.me/theorems/0afe526d-a595-5500-8efd-c8fbce58ef97
-- title:
--   Global Theory: exists is Affine Quotient iff
-- statement:
--   The Global Theory construction uses the exists is Affine Quotient iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L651-L657
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L651-L657

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
variable {G : Type v} [Group G] {X Y Z : Scheme.{u}}

theorem GlobalTheory.exists_isAffineQuotient_iff [Finite G] (ρ : G →* Aut X) :
    (∃ (Y : Scheme.{u}) (π : X ⟶ Y), IsAffineQuotient ρ π) ↔ OrbitsInAffineOpens ρ := by sorry
