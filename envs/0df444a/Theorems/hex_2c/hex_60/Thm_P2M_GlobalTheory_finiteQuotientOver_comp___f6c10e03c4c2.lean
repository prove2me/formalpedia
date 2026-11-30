-- Prove2me | Theorems.hex_2c.hex_60.Thm_P2M_GlobalTheory_finiteQuotientOver_comp___f6c10e03c4c2
-- name    : P2M_GlobalTheory_finiteQuotientOver_comp___f6c10e03c4c2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:26.823052+00:00
-- url     : https://prove2.me/theorems/2c60dba2-6452-50dd-b9dd-0c2c6d98ef91
-- title:
--   P2 M Global Theory finite Quotient Over comp   f6c10e03c4c2: P2 M Global Theory finite Quotient Over comp   f6c10e03c4c2
-- statement:
--   The P2 M Global Theory finite Quotient Over comp   f6c10e03c4c2 construction uses the P2 M Global Theory finite Quotient Over comp   f6c10e03c4c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L837-L841
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L837-L841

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
variable {S : Scheme.{u}} {X : Over S}
variable (ρ : G →* Aut X) [Finite G] [OrbitsInAffineOpens (overAction ρ)]

theorem P2M_GlobalTheory_finiteQuotientOver_comp___f6c10e03c4c2 (g : G) :
    (ρ g).hom ≫ finiteQuotientOver.π ρ = finiteQuotientOver.π ρ := by sorry

alias «GlobalTheory».«finiteQuotientOver».«comp_π» := P2M_GlobalTheory_finiteQuotientOver_comp___f6c10e03c4c2
