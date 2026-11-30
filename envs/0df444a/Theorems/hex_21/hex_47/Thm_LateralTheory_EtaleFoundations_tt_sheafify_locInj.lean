-- Prove2me | Theorems.hex_21.hex_47.Thm_LateralTheory_EtaleFoundations_tt_sheafify_locInj
-- name    : LateralTheory.EtaleFoundations.tt_sheafify_locInj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:34.789377+00:00
-- url     : https://prove2.me/theorems/2147afc9-9861-52d1-b2a6-43a720a0c4e2
-- title:
--   Etale Foundations: tt sheafify loc Inj
-- statement:
--   The Etale Foundations construction uses the tt sheafify loc Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfLoc.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfLoc.lean#L16-L21

import Definitions.hex_f2.hex_53.Def_Development_EtaleCohomology_TateTwists_TtTensExPf
import Definitions.hex_67.hex_fe.Def_Development_EtaleCohomology_TateTwists_TtTensExPfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.tt_sheafify_locInj (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) (U : Scheme.{0})
    (x : P.obj (op U)) (hx : ((toSheafify Scheme.etaleTopology.{0} P).app (op U)).hom x = 0) :
    Loc U fun _ g => (P.map g.op).hom x = 0 := by sorry
