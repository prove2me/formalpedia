-- Prove2me | Theorems.hex_01.hex_45.Thm_LateralTheory_CohomologicalPurity_ZornPf_rs_sub
-- name    : LateralTheory.CohomologicalPurity.ZornPf.rs_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:54.941197+00:00
-- url     : https://prove2.me/theorems/01450911-d0dc-574b-9846-e5c593268aee
-- title:
--   Zorn Pf: rs sub
-- statement:
--   The Zorn Pf construction uses the rs sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZornPf.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZornPf.lean#L20-L21

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_e3.hex_b9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZornPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZornPf
open LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.ZornPf.rs_sub {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} {U V : X.Opens} (h : U ≤ V)
    (a b : Sec G V.toScheme) : rs h (a - b) = rs h a - rs h b := by sorry
