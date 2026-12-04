-- Prove2me | Theorems.hex_30.hex_e6.Thm_P2M_GlobalTheory_SplitLift_conj__s_8b40278fe178
-- name    : P2M_GlobalTheory_SplitLift_conj__s_8b40278fe178
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:07.814279+00:00
-- url     : https://prove2.me/theorems/30e61557-b728-5612-a7a6-ca9cabf9da73
-- title:
--   P2 M Global Theory Split Lift conj  s 8b40278fe178: P2 M Global Theory Split Lift conj  s 8b40278fe178
-- statement:
--   The P2 M Global Theory Split Lift conj  s 8b40278fe178 construction uses the P2 M Global Theory Split Lift conj  s 8b40278fe178 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L77-L78

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem P2M_GlobalTheory_SplitLift_conj__s_8b40278fe178 (s : SplitPlace L) (a : s.v.adicCompletion L⁺) : conjAL L (ιs s a) = ιs s a := by sorry

alias «GlobalTheory».«SplitLift».«conj_ιs» := P2M_GlobalTheory_SplitLift_conj__s_8b40278fe178
