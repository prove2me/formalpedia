-- Prove2me | Theorems.hex_40.hex_ab.Thm_PositivityTheory_RgJS_CauchySplitting_poly_mul_gaussian_le_const
-- name    : PositivityTheory.RgJS.CauchySplitting.poly_mul_gaussian_le_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:48.286859+00:00
-- url     : https://prove2.me/theorems/40abcd1b-fd7c-5d19-9b78-8c3f66a76711
-- title:
--   Cauchy Splitting: poly mul gaussian le const
-- statement:
--   The Cauchy Splitting construction uses the poly mul gaussian le const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L145-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L145-L164

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_da.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLocalisation_PolyMulGaussianLeConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Classical
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.CauchySplitting

theorem PositivityTheory.RgJS.CauchySplitting.poly_mul_gaussian_le_const (N : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    ((1 - x)⁻¹) ^ N - 1 ≤ (2 * N * 2 ^ N) * x := by sorry
