-- Prove2me | Theorems.hex_28.hex_46.Thm_LateralTheory_E_LeafNatOnePf_LeafNatOne_of
-- name    : LateralTheory.E.LeafNatOnePf.LeafNatOne_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:53.847139+00:00
-- url     : https://prove2.me/theorems/28467c18-61c1-4b19-9f6e-2c924abd72aa
-- title:
--   Leaf Nat One Pf: Leaf Nat One of
-- statement:
--   The Leaf Nat One Pf construction uses the Leaf Nat One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatOnePf.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatOnePf.lean#L37-L48

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_65.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatOnePf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatOnePf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafNatOnePf.LeafNatOne_of (hOne : LateralTheory.E.CupProductRingLaws.LeafOneSpec) : LateralTheory.E.CupProductRingLaws.LeafNatOne := by sorry
