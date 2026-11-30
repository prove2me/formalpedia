-- Prove2me | Theorems.hex_28.hex_aa.Thm_LateralTheory_E_LeafHalf1Pf_jmF
-- name    : LateralTheory.E.LeafHalf1Pf.jmF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:03.567112+00:00
-- url     : https://prove2.me/theorems/28aaf1bd-4b9f-5f28-9548-06f2e0a2a452
-- title:
--   Leaf Half1 Pf: jm F
-- statement:
--   The Leaf Half1 Pf construction uses the jm F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L202-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L202-L222

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.jmF {a b : ℕ} {A : Type} [CommRing A] {J : Type} [Category J] (F G : J ⥤ U1 a b A)
    (h1 : F ⋙ toUm a b A = G ⋙ toUm a b A) (h2 : F ⋙ toProd a b A = G ⋙ toProd a b A) : F = G := by sorry
