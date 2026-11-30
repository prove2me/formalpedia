-- Prove2me | Theorems.hex_36.hex_12.Thm_GlobalTheory_quotientDiagram_obj
-- name    : GlobalTheory.quotientDiagram_obj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:31.268871+00:00
-- url     : https://prove2.me/theorems/36124dd9-984a-5c7c-a2fd-f42dab00f9ea
-- title:
--   Global Theory: quotient Diagram obj
-- statement:
--   The Global Theory construction uses the quotient Diagram obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L250-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L250-L251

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
variable (ρ : G →* Aut X)

theorem GlobalTheory.quotientDiagram_obj (U : StableAffineOpens ρ) :
    (quotientDiagram ρ).obj U = Spec (.of (invariantSections ρ U.toOpens U.stable)) := by sorry
