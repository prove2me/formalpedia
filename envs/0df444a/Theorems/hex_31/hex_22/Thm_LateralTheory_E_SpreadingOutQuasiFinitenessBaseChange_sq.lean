-- Prove2me | Theorems.hex_31.hex_22.Thm_LateralTheory_E_SpreadingOutQuasiFinitenessBaseChange_sq
-- name    : LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange.sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:24.493269+00:00
-- url     : https://prove2.me/theorems/3122cf16-3cc6-5a46-84a2-3ac431cef88b
-- title:
--   Spreading Out Quasi Finiteness Base Change: sq
-- statement:
--   The Spreading Out Quasi Finiteness Base Change construction uses the sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFinitenessBaseChange.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFinitenessBaseChange.lean#L12-L17

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_4f.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFinitenessBaseChange
import Theorems.hex_85.hex_73.Thm_LateralTheory_E_LeafPropsDescendPf_BaseChange_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange

theorem LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange.sq {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' : Subalgebra k Ω} (hR : R ≤ R')
    {C D : Scheme.{0}} {c : C ⟶ Sp Ω} {q : D ⟶ Sp R} {v : C ⟶ D} (hv : IsPullback v c q (toR R)) :
    IsPullback (pullback.lift v (c ≫ toR R') (by rw [Category.assoc, toR_incl]; exact hv.w)) c
      (pullback.snd q (incl hR)) (toR R') := by sorry
