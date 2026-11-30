-- Prove2me | Theorems.hex_3f.hex_2f.Thm_P2M_GlobalTheory_finiteQuotient_existsUnique___comp_eq_9e3b4f8459de
-- name    : P2M_GlobalTheory_finiteQuotient_existsUnique___comp_eq_9e3b4f8459de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:19:56.337488+00:00
-- url     : https://prove2.me/theorems/3f2fb81e-8b4c-5e78-b115-ea7959f7c20f
-- title:
--   P2 M Global Theory finite Quotient exists Unique   comp eq 9e3b4f8459de: P2 M Global Theory finite Quotient exists Unique   comp eq 9e3b4f8459de
-- statement:
--   The P2 M Global Theory finite Quotient exists Unique   comp eq 9e3b4f8459de construction uses the P2 M Global Theory finite Quotient exists Unique   comp eq 9e3b4f8459de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L514-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L514-L515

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

theorem P2M_GlobalTheory_finiteQuotient_existsUnique___comp_eq_9e3b4f8459de (f : X ⟶ Z) (hf : ∀ g, (ρ g).hom ≫ f = f) :
    ∃! f' : finiteQuotient ρ ⟶ Z, π ρ ≫ f' = f := by sorry

alias «GlobalTheory».«finiteQuotient».«existsUnique_π_comp_eq» := P2M_GlobalTheory_finiteQuotient_existsUnique___comp_eq_9e3b4f8459de
