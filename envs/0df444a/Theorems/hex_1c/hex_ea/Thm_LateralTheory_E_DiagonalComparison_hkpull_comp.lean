-- Prove2me | Theorems.hex_1c.hex_ea.Thm_LateralTheory_E_DiagonalComparison_hkpull_comp
-- name    : LateralTheory.E.DiagonalComparison.hkpull_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:13.697999+00:00
-- url     : https://prove2.me/theorems/1cea1ed8-e338-51a7-aa1b-d7b99f0a37c8
-- title:
--   Diagonal Comparison: hkpull comp
-- statement:
--   The Diagonal Comparison construction uses the hkpull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L8-L12

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_1c.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_DiagonalComparison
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
open LateralTheory LateralTheory.E LateralTheory.E.DiagonalComparison

theorem LateralTheory.E.DiagonalComparison.hkpull_comp {R : Type} [CommRing R] {K L M : Cx R} (a : K ⟶ L) (b : L ⟶ M) (F : Shv R) (n : ℤ)
    (x : HK R M F n) : HK.pull R (a ≫ b) F n x = HK.pull R a F n (HK.pull R b F n x) := by sorry
