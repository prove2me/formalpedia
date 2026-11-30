-- Prove2me | Theorems.hex_1f.hex_d0.Thm_GroundTheory_GroupCoh_herbrandQuotient_eq_mul_of_shortExact
-- name    : GroundTheory.GroupCoh.herbrandQuotient_eq_mul_of_shortExact
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:19:39.115224+00:00
-- url     : https://prove2.me/theorems/1fd0c0b7-acc1-435d-bcd2-7175b3eb0dc6
-- title:
--   Group Coh: herbrand Quotient eq mul of short Exact
-- statement:
--   The Group Coh construction uses the herbrand Quotient eq mul of short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/HerbrandAbstract.lean#L387-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/HerbrandAbstract.lean#L387-L405

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.GroupCoh
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {fA gA : A →+ A} {fB gB : B →+ B} {fC gC : C →+ C} {i : A →+ B} {p : B →+ C}

theorem GroundTheory.GroupCoh.herbrandQuotient_eq_mul_of_shortExact (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0)
    (hA : HasHerbrandQuotient fA gA) (hC : HasHerbrandQuotient fC gC) :
    herbrandQuotient fB gB = herbrandQuotient fA gA * herbrandQuotient fC gC := by sorry
