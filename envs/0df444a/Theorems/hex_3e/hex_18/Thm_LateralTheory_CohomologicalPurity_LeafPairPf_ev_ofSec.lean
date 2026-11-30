-- Prove2me | Theorems.hex_3e.hex_18.Thm_LateralTheory_CohomologicalPurity_LeafPairPf_ev_ofSec
-- name    : LateralTheory.CohomologicalPurity.LeafPairPf.ev_ofSec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:17.627241+00:00
-- url     : https://prove2.me/theorems/3e182946-8f73-56f5-af13-59b9958a5324
-- title:
--   Leaf Pair Pf: ev of Sec
-- statement:
--   The Leaf Pair Pf construction uses the ev of Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPairPf.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPairPf.lean#L43-L44

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Definitions.hex_88.hex_5c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPairPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPairPf

theorem LateralTheory.CohomologicalPurity.LeafPairPf.ev_ofSec {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} (s : Sec G X) : DictPf.ev (ofSec G s) = s := by sorry
