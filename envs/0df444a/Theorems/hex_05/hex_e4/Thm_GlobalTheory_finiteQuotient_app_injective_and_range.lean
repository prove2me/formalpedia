-- Prove2me | Theorems.hex_05.hex_e4.Thm_GlobalTheory_finiteQuotient_app_injective_and_range
-- name    : GlobalTheory.finiteQuotient.app_injective_and_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:15:19.48175+00:00
-- url     : https://prove2.me/theorems/05e4dbb4-2a6e-5520-860c-613a24cdefc5
-- title:
--   finite Quotient: app injective and range
-- statement:
--   The finite Quotient construction uses the app injective and range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L501-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L501-L503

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
open GlobalTheory.finiteQuotient
variable (ρ : G →* Aut X) [Finite G] [OrbitsInAffineOpens ρ]

theorem GlobalTheory.finiteQuotient.app_injective_and_range (W : (finiteQuotient ρ).Opens) :
    Function.Injective ((π ρ).app W) ∧
      Set.range ((π ρ).app W) = {s | IsInvariantSection ρ (π ρ ⁻¹ᵁ W) s} := by sorry
