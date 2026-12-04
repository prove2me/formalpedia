-- Prove2me | Theorems.hex_23.hex_e8.Thm_P2M_GlobalTheory_T_norm_toL_map_pInf_le__fd61d05ca131
-- name    : P2M_GlobalTheory_T_norm_toL_map_pInf_le__fd61d05ca131
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:03.989024+00:00
-- url     : https://prove2.me/theorems/23e85227-346b-5756-af3f-3bc808dde26f
-- title:
--   P2 M Global Theory T norm to L map p Inf le  fd61d05ca131: P2 M Global Theory T norm to L map p Inf le  fd61d05ca131
-- statement:
--   The P2 M Global Theory T norm to L map p Inf le  fd61d05ca131 construction uses the P2 M Global Theory T norm to L map p Inf le  fd61d05ca131 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormToLMapPInfLeStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormToLMapPInfLeStatement.lean#L10-L13

import Mathlib
import Definitions.hex_81.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLe
import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_norm_toL_map_pInf_le__fd61d05ca131 : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∃ c : ℝ, 0 ≤ c ∧
    ∀ M : Matrix (Fin a) (Fin a) (Ad E),
      ‖toL (M.map (pInf E))‖ ≤ c * ‖GroundTheory.Automorphic.CuspidalSpectrum.archMat E a M‖ := by sorry

alias «GlobalTheory».«T».«norm_toL_map_pInf_le'» := P2M_GlobalTheory_T_norm_toL_map_pInf_le__fd61d05ca131
