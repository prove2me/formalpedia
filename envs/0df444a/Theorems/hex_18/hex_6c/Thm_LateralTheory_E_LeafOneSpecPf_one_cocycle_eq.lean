-- Prove2me | Theorems.hex_18.hex_6c.Thm_LateralTheory_E_LeafOneSpecPf_one_cocycle_eq
-- name    : LateralTheory.E.LeafOneSpecPf.one_cocycle_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:26.789842+00:00
-- url     : https://prove2.me/theorems/186c57b0-f202-4f8e-b704-2df4396c4f66
-- title:
--   Leaf One Spec Pf: one cocycle eq
-- statement:
--   The Leaf One Spec Pf construction uses the one cocycle eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L73-L82

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneSpecPf
open LateralTheory.E.CupProductRingLaws

theorem LateralTheory.E.LeafOneSpecPf.one_cocycle_eq (hB : LeafCochain0Ext) (hC : LeafSecPrimLocal) (q : ℕ) [NeZero q] (E : Spc) (hE : Inv q E)
    (α β : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0) (hα : IsOneCocycle q E α) (hβ : IsOneCocycle q E β) :
    α = β := by sorry
