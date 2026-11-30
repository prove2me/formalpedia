-- Prove2me | Theorems.hex_29.hex_4c.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_sum
-- name    : LateralTheory.CohomologicalPurity.TubeCut.eqv_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:28.133555+00:00
-- url     : https://prove2.me/theorems/294ca29a-20f4-501c-9197-4697aa0eade8
-- title:
--   Tube Cut: eqv sum
-- statement:
--   The Tube Cut construction uses the eqv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L34-L47

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.eqv_sum (hS : LeafSum) {R : Type} [CommRing R] (F : Shv R) {A : Type} {E' E : A → Spc} (c' : Cofan E')
    (c : Cofan E) (h' : Nonempty (IsColimit c')) (h : Nonempty (IsColimit c)) (f : c'.pt ⟶ c.pt)
    (fa : ∀ a, E' a ⟶ E a) (hf : ∀ a, c'.inj a ≫ f = fa a ≫ c.inj a) (he : ∀ a, Eqv R (fa a) F) : Eqv R f F := by sorry
