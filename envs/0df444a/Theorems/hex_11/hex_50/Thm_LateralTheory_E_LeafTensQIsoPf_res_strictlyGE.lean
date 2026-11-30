-- Prove2me | Theorems.hex_11.hex_50.Thm_LateralTheory_E_LeafTensQIsoPf_res_strictlyGE
-- name    : LateralTheory.E.LeafTensQIsoPf.res_strictlyGE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:54.404483+00:00
-- url     : https://prove2.me/theorems/1150835e-36ef-5799-9784-bf9a8183df4d
-- title:
--   Leaf Tens QIso Pf: res strictly GE
-- statement:
--   The Leaf Tens QIso Pf construction uses the res strictly GE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoPf.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoPf.lean#L25-L26

import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensQIsoPf

theorem LateralTheory.E.LeafTensQIsoPf.res_strictlyGE (R : Type) [CommRing R] (F : Shv R) : (res R F).IsStrictlyGE 0 := by sorry
