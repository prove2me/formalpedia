-- Prove2me | Theorems.hex_29.hex_98.Thm_P2M_GlobalTheory_SplitLift_proj__s_4573995aec43
-- name    : P2M_GlobalTheory_SplitLift_proj__s_4573995aec43
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:19.12249+00:00
-- url     : https://prove2.me/theorems/29987da9-efbe-5a2c-b50c-a21b7c7a44d2
-- title:
--   P2 M Global Theory Split Lift proj  s 4573995aec43: P2 M Global Theory Split Lift proj  s 4573995aec43
-- statement:
--   The P2 M Global Theory Split Lift proj  s 4573995aec43 construction uses the P2 M Global Theory Split Lift proj  s 4573995aec43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L67-L68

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

theorem P2M_GlobalTheory_SplitLift_proj__s_4573995aec43 (s : SplitPlace L) (a : s.v.adicCompletion L⁺) : s.proj (ιs s a) = a := by sorry

alias «GlobalTheory».«SplitLift».«proj_ιs» := P2M_GlobalTheory_SplitLift_proj__s_4573995aec43
