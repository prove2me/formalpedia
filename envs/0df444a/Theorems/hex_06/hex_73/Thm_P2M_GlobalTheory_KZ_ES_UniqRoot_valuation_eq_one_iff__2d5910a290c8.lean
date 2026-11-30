-- Prove2me | Theorems.hex_06.hex_73.Thm_P2M_GlobalTheory_KZ_ES_UniqRoot_valuation_eq_one_iff__2d5910a290c8
-- name    : P2M_GlobalTheory_KZ_ES_UniqRoot_valuation_eq_one_iff__2d5910a290c8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:45:18.684752+00:00
-- url     : https://prove2.me/theorems/06731105-bd6a-5883-9d34-02ae7c3d517d
-- title:
--   P2 M Global Theory KZ ES Uniq Root valuation eq one iff  2d5910a290c8: P2 M Global Theory KZ ES Uniq Root valuation eq one iff  2d5910a290c8
-- statement:
--   The P2 M Global Theory KZ ES Uniq Root valuation eq one iff  2d5910a290c8 construction uses the P2 M Global Theory KZ ES Uniq Root valuation eq one iff  2d5910a290c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussValuationUniqueOnLthRootLevelFields.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussValuationUniqueOnLthRootLevelFields.lean#L46-L56

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGaussStatement
import Definitions.hex_5b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunctionStatement
import Definitions.hex_53.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.UniqRoot

theorem P2M_GlobalTheory_KZ_ES_UniqRoot_valuation_eq_one_iff__2d5910a290c8 {K : Type} [Field K] (W : ValuationSubring K) (x : K) :
    W.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ W ∧ x⁻¹ ∈ W := by sorry

alias «GlobalTheory».«KZ».«ES».«UniqRoot».«valuation_eq_one_iff'» := P2M_GlobalTheory_KZ_ES_UniqRoot_valuation_eq_one_iff__2d5910a290c8
