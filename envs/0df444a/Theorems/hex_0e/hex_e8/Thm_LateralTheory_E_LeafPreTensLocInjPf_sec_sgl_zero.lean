-- Prove2me | Theorems.hex_0e.hex_e8.Thm_LateralTheory_E_LeafPreTensLocInjPf_sec_sgl_zero
-- name    : LateralTheory.E.LeafPreTensLocInjPf.sec_sgl_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:45.428816+00:00
-- url     : https://prove2.me/theorems/0ee895ed-e2ca-5b15-8428-d5b2e97a23d5
-- title:
--   Leaf Pre Tens Loc Inj Pf: sec sgl zero
-- statement:
--   The Leaf Pre Tens Loc Inj Pf construction uses the sec sgl zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L13-L18

import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
import Definitions.hex_b1.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafPreTensLocInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafPreTensLocInjPf
open LateralTheory.E.LeafTensMonoPf LateralTheory.E.LeafTwPairExistsPf LateralTheory.E.LeafPairExtPf2
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafPreTensLocInjPf.sec_sgl_zero (F : Shv R) {s : ℤ} (hs : s ≠ 0) {U : Scheme.{0}} (a : Sec ((sgl F).X s) U) : a = 0 := by sorry
