-- Prove2me | Theorems.hex_04.hex_82.Thm_LateralTheory_E_DiagonalComparison_LeafCompare_of
-- name    : LateralTheory.E.DiagonalComparison.LeafCompare_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:54:45.705895+00:00
-- url     : https://prove2.me/theorems/048296ff-1692-59d1-9b7b-c7a0b72a984a
-- title:
--   Diagonal Comparison: Leaf Compare of
-- statement:
--   The Diagonal Comparison construction uses the Leaf Compare of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L65-L81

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

theorem LateralTheory.E.DiagonalComparison.LeafCompare_of : LateralTheory.E.LeafSSCut.LeafCompare := by sorry
