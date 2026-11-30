-- Prove2me | Theorems.hex_43.hex_1b.Thm_P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_C__2833999eb5b4
-- name    : P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_C__2833999eb5b4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:24:54.396252+00:00
-- url     : https://prove2.me/theorems/431b769f-3210-542f-8d0e-577f75b200b8
-- title:
--   P2 M Global Theory Iso Triv Lin Change deriv At0 C  2833999eb5b4: P2 M Global Theory Iso Triv Lin Change deriv At0 C  2833999eb5b4
-- statement:
--   The P2 M Global Theory Iso Triv Lin Change deriv At0 C  2833999eb5b4 construction uses the P2 M Global Theory Iso Triv Lin Change deriv At0 C  2833999eb5b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L69-L72

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_46.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstCoeffOperatorLinearSubstitutionProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.LinChange
open MvPowerSeries GlobalTheory.FGDepth
variable {K : Type} [Field K] {σ : Type}

theorem P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_C__2833999eb5b4 (a : K) (g : MvPowerSeries σ K) :
    derivAt0 (MvPolynomial.C a) g = a * constantCoeff g := by sorry

alias «GlobalTheory».«IsoTriv».«LinChange».«derivAt0_C'» := P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_C__2833999eb5b4
