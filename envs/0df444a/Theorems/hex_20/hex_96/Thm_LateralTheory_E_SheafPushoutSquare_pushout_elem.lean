-- Prove2me | Theorems.hex_20.hex_96.Thm_LateralTheory_E_SheafPushoutSquare_pushout_elem
-- name    : LateralTheory.E.SheafPushoutSquare.pushout_elem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:01.025064+00:00
-- url     : https://prove2.me/theorems/20966683-3ef6-581f-aa5d-fc8ee1ba3109
-- title:
--   Sheaf Pushout Square: pushout elem
-- statement:
--   The Sheaf Pushout Square construction uses the pushout elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SheafPushoutSquare.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SheafPushoutSquare.lean#L8-L24

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_5d.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_SheafPushoutSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.SheafPushoutSquare

theorem LateralTheory.E.SheafPushoutSquare.pushout_elem {R : Type} [CommRing R] {MA MB MC : PMod R} (a : MA ⟶ MB) (b : MA ⟶ MC) (T : Scheme.{0}ᵒᵖ)
    (z : (pushout a b).obj T) : ∃ (x : MB.obj T) (y : MC.obj T),
      ((pushout.inl a b).app T).hom x + ((pushout.inr a b).app T).hom y = z := by sorry
