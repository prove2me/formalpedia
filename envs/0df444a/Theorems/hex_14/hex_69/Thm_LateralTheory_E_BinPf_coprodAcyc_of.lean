-- Prove2me | Theorems.hex_14.hex_69.Thm_LateralTheory_E_BinPf_coprodAcyc_of
-- name    : LateralTheory.E.BinPf.coprodAcyc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:21.398586+00:00
-- url     : https://prove2.me/theorems/146949f2-62a0-5820-b3d8-82a0c6244df2
-- title:
--   Bin Pf: coprod Acyc of
-- statement:
--   The Bin Pf construction uses the coprod Acyc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L47-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L47-L70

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

theorem LateralTheory.E.BinPf.coprodAcyc_of (hC : ChainsCoprod) : CoprodAcyc := by sorry
