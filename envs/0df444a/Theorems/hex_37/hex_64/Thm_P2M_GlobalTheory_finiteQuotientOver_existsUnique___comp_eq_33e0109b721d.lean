-- Prove2me | Theorems.hex_37.hex_64.Thm_P2M_GlobalTheory_finiteQuotientOver_existsUnique___comp_eq_33e0109b721d
-- name    : P2M_GlobalTheory_finiteQuotientOver_existsUnique___comp_eq_33e0109b721d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:27.858437+00:00
-- url     : https://prove2.me/theorems/3764f40b-b927-5bb2-b117-024e447edb35
-- title:
--   P2 M Global Theory finite Quotient Over exists Unique   comp eq 33e0109b721d: P2 M Global Theory finite Quotient Over exists Unique   comp eq 33e0109b721d
-- statement:
--   The P2 M Global Theory finite Quotient Over exists Unique   comp eq 33e0109b721d construction uses the P2 M Global Theory finite Quotient Over exists Unique   comp eq 33e0109b721d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L843-L856
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L843-L856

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

theorem P2M_GlobalTheory_finiteQuotientOver_existsUnique___comp_eq_33e0109b721d {T : Over S} (f : X ⟶ T)
    (hf : ∀ g, (ρ g).hom ≫ f = f) :
    ∃! f' : finiteQuotientOver ρ ⟶ T, finiteQuotientOver.π ρ ≫ f' = f := by sorry

alias «GlobalTheory».«finiteQuotientOver».«existsUnique_π_comp_eq» := P2M_GlobalTheory_finiteQuotientOver_existsUnique___comp_eq_33e0109b721d
