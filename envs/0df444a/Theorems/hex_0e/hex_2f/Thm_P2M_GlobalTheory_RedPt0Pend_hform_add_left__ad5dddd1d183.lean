-- Prove2me | Theorems.hex_0e.hex_2f.Thm_P2M_GlobalTheory_RedPt0Pend_hform_add_left__ad5dddd1d183
-- name    : P2M_GlobalTheory_RedPt0Pend_hform_add_left__ad5dddd1d183
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:49:31.052892+00:00
-- url     : https://prove2.me/theorems/0e2fde57-13f3-540e-b0f8-1fe62c3ad5f0
-- title:
--   P2 M Global Theory Red Pt0 Pend hform add left  ad5dddd1d183: P2 M Global Theory Red Pt0 Pend hform add left  ad5dddd1d183
-- statement:
--   The P2 M Global Theory Red Pt0 Pend hform add left  ad5dddd1d183 construction uses the P2 M Global Theory Red Pt0 Pend hform add left  ad5dddd1d183 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralPendingObjectSymmetricFormsLevel.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralPendingObjectSymmetricFormsLevel.lean#L78-L80

import Mathlib
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_e5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FnOfMapInjective
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ClassLatticeSelfDual
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsLocBasisClsP
import Definitions.hex_bd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoMTSOfGaInv
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PtCoMemIntSpan
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPtEmbOfCoordInt
import Definitions.hex_4b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPendingObjectSymmetricFormsLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
open GlobalTheory GlobalTheory.RedPt0Pend
open Matrix

theorem P2M_GlobalTheory_RedPt0Pend_hform_add_left__ad5dddd1d183 {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (x x' y : Fin n → E) :
    Formalism.UG.hform σ J (x + x') y = Formalism.UG.hform σ J x y + Formalism.UG.hform σ J x' y := by sorry

alias «GlobalTheory».«RedPt0Pend».«hform_add_left'» := P2M_GlobalTheory_RedPt0Pend_hform_add_left__ad5dddd1d183
