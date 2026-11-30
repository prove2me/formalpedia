-- Prove2me | Theorems.hex_46.hex_70.Thm_LateralTheory_E_LeafTermsPf_LeafTerms_of
-- name    : LateralTheory.E.LeafTermsPf.LeafTerms_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:11.443496+00:00
-- url     : https://prove2.me/theorems/46703a48-6759-5f9f-8ff5-8f6804673adb
-- title:
--   Leaf Terms Pf: Leaf Terms of
-- statement:
--   The Leaf Terms Pf construction uses the Leaf Terms of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L119-L122

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafTermsPf.LeafTerms_of : LateralTheory.E.LeafSSCut.LeafTerms := by sorry
