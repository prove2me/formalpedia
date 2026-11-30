-- Prove2me | Theorems.hex_25.hex_3d.Thm_Formalism_MainNotions_product_first_zeroth_parts_col_heq
-- name    : Formalism.MainNotions.product_first_zeroth_parts.col_heq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:06:56.142131+00:00
-- url     : https://prove2.me/theorems/253d714b-0fa6-5834-998e-a4312b4c0766
-- title:
--   product first zeroth parts: col heq
-- statement:
--   The product first zeroth parts construction uses the col heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L401-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L401-L404

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.BasicNotions.DV
variable {D : D7}

theorem Formalism.MainNotions.product_first_zeroth_parts.col_heq {R : Ranks} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R} {C C' : ColumnChain R Tau hc} (h : C' = C)
    (a : ℂ) (φ' : C'.cls 0 → C'.Y 0 → ℂ) (φ : C.cls 0 → C.Y 0 → ℂ) (hφ : HEq φ' φ) :
    HEq (a • C'.col φ') (a • C.col φ) := by sorry
