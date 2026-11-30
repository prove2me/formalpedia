-- Prove2me | Theorems.hex_2e.hex_f1.Thm_LateralTheory_E_LeafVanVPf_free_empty
-- name    : LateralTheory.E.LeafVanVPf.free_empty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:15.255807+00:00
-- url     : https://prove2.me/theorems/2ef14766-2c6d-5d2b-964c-1102285acf6a
-- title:
--   Leaf Van VPf: free empty
-- statement:
--   The Leaf Van VPf construction uses the free empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L8-L23

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_a2.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanVPf

theorem LateralTheory.E.LeafVanVPf.free_empty (R : Type) [CommRing R] (X : Scheme.{0}) [IsEmpty X] : IsZero ((free R).obj (yoneda.obj X)) := by sorry
