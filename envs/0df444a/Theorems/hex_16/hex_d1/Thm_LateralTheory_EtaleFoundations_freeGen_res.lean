-- Prove2me | Theorems.hex_16.hex_d1.Thm_LateralTheory_EtaleFoundations_freeGen_res
-- name    : LateralTheory.EtaleFoundations.freeGen_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:33:46.550834+00:00
-- url     : https://prove2.me/theorems/16d1661f-24d3-50d2-9abc-497e266bfee1
-- title:
--   Etale Foundations: free Gen res
-- statement:
--   The Etale Foundations construction uses the free Gen res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L48-L57

import Definitions.hex_2b.hex_c7.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.freeGen_res {R : Type} [CommRing R] (P : PSh) {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)) :
    (((free R).obj P).obj.map g.op).hom (freeGen R P U x) = freeGen R P V (P.map g.op x) := by sorry
