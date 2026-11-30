-- Prove2me | Theorems.hex_01.hex_55.Thm_P2M_GlobalTheory_finiteQuotient_isFinite___of_isFreeAction_68826d8f8c25
-- name    : P2M_GlobalTheory_finiteQuotient_isFinite___of_isFreeAction_68826d8f8c25
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:32.643021+00:00
-- url     : https://prove2.me/theorems/01559bb3-c77f-58fd-a034-08cc68685be7
-- title:
--   P2 M Global Theory finite Quotient is Finite   of is Free Action 68826d8f8c25: P2 M Global Theory finite Quotient is Finite   of is Free Action 68826d8f8c25
-- statement:
--   The P2 M Global Theory finite Quotient is Finite   of is Free Action 68826d8f8c25 construction uses the P2 M Global Theory finite Quotient is Finite   of is Free Action 68826d8f8c25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L535-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L535-L535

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
variable {ρ}

theorem P2M_GlobalTheory_finiteQuotient_isFinite___of_isFreeAction_68826d8f8c25 (hρ : IsFreeAction ρ) : IsFinite (π ρ) := by sorry

alias «GlobalTheory».«finiteQuotient».«isFinite_π_of_isFreeAction» := P2M_GlobalTheory_finiteQuotient_isFinite___of_isFreeAction_68826d8f8c25
