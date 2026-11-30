-- Prove2me | Theorems.hex_15.hex_a0.Thm_LateralTheory_E_BinPf_hkpull_id
-- name    : LateralTheory.E.BinPf.hkpull_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:11.914492+00:00
-- url     : https://prove2.me/theorems/15a0f07d-1e9a-5a2e-8d8e-fc13a60ee498
-- title:
--   Bin Pf: hkpull id
-- statement:
--   The Bin Pf construction uses the hkpull id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L36-L40

import Definitions.hex_3c.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ProdAcycPf
import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.BinPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

theorem LateralTheory.E.BinPf.hkpull_id {R : Type} [CommRing R] {K : Cx R} (F : Shv R) (n : ℤ)
    (x : HK R K F n) : HK.pull R (𝟙 K) F n x = x := by sorry
