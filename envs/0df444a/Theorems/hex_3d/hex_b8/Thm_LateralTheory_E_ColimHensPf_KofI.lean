-- Prove2me | Theorems.hex_3d.hex_b8.Thm_LateralTheory_E_ColimHensPf_KofI
-- name    : LateralTheory.E.ColimHensPf.KofI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:57:06.039643+00:00
-- url     : https://prove2.me/theorems/3db8c7d5-c815-590d-a312-cd71170d3e79
-- title:
--   Colim Hens Pf: Kof I
-- statement:
--   The Colim Hens Pf construction uses the Kof I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L34-L38

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}

theorem LateralTheory.E.ColimHensPf.KofI (c : Cocone D) (I : Ideal B) {j : J} {x : D.obj j} (hx : x ∈ I.map (β.app j).hom) :
    (c.ι.app j).hom x ∈ I.map (phi β c) := by sorry
