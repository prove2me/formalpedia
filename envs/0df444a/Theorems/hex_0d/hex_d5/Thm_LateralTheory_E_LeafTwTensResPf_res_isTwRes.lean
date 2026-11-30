-- Prove2me | Theorems.hex_0d.hex_d5.Thm_LateralTheory_E_LeafTwTensResPf_res_isTwRes
-- name    : LateralTheory.E.LeafTwTensResPf.res_isTwRes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:55.333699+00:00
-- url     : https://prove2.me/theorems/0dd56b65-c19e-4709-8542-811bf913e6e5
-- title:
--   Leaf Tw Tens Res Pf: res is Tw Res
-- statement:
--   The Leaf Tw Tens Res Pf construction uses the res is Tw Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensResPf.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensResPf.lean#L18-L24

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_85.hex_a7.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairTwistResolutionMul
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Definitions.hex_e3.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensResPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensResPf

theorem LateralTheory.E.LeafTwTensResPf.res_isTwRes (q : ℕ) [NeZero q] (i : ℤ) :
    IsTwRes q i (res (ZMod q) (tw q i)) (fun _ ζ => resGen i ζ) := by sorry
