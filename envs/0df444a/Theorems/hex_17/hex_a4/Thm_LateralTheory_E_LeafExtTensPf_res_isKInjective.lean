-- Prove2me | Theorems.hex_17.hex_a4.Thm_LateralTheory_E_LeafExtTensPf_res_isKInjective
-- name    : LateralTheory.E.LeafExtTensPf.res_isKInjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:13.194062+00:00
-- url     : https://prove2.me/theorems/17a4527b-5cbe-50f8-a307-718c20466cda
-- title:
--   Leaf Ext Tens Pf: res is KInjective
-- statement:
--   The Leaf Ext Tens Pf construction uses the res is KInjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L8-L9

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafExtTensPf

theorem LateralTheory.E.LeafExtTensPf.res_isKInjective (R : Type) [CommRing R] (F : Shv R) : (res R F).IsKInjective := by sorry
