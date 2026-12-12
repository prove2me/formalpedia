-- Prove2me | Theorems.hex_28.hex_dc.Thm_GlobalTheory_GenericFibreChart_isPullback_of_comp_mono
-- name    : GlobalTheory.GenericFibreChart.isPullback_of_comp_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:24:32.07475+00:00
-- url     : https://prove2.me/theorems/28dc57f4-0bf7-58a5-8696-b29eb3272e8d
-- title:
--   Generic Fibre Chart: is Pullback of comp mono
-- statement:
--   The Generic Fibre Chart construction uses the is Pullback of comp mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackGeneric.lean#L26-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackGeneric.lean#L26-L41

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_83.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackGeneric
import Theorems.hex_42.hex_6e.Thm_GlobalTheory_ZJ_isPullback_of_comp_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.GenericFibreChart

theorem GlobalTheory.GenericFibreChart.isPullback_of_comp_mono {C : Type*} [Category C] {P X Y W Z : C} {p : P ⟶ X} {q : P ⟶ Y}
    {a : X ⟶ W} {g : Y ⟶ W} (m : W ⟶ Z) [Mono m] (H : IsPullback p q (a ≫ m) (g ≫ m)) :
    IsPullback p q a g := by sorry
