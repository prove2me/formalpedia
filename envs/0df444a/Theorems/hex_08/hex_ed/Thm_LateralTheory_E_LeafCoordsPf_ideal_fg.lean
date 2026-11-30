-- Prove2me | Theorems.hex_08.hex_ed.Thm_LateralTheory_E_LeafCoordsPf_ideal_fg
-- name    : LateralTheory.E.LeafCoordsPf.ideal_fg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:53.772934+00:00
-- url     : https://prove2.me/theorems/08edc7cd-4f65-4e43-818d-c4bdc4c53fdd
-- title:
--   Leaf Coords Pf: ideal fg
-- statement:
--   The Leaf Coords Pf construction uses the ideal fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L45-L52

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise

theorem LateralTheory.E.LeafCoordsPf.ideal_fg {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (n m : ℕ)
    (hB : Algebra.IsStandardSmoothOfRelativeDimension n A B)
    (hBI : Algebra.IsStandardSmoothOfRelativeDimension m A (B ⧸ I)) : I.FG := by sorry
