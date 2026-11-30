-- Prove2me | Theorems.hex_33.hex_ad.Thm_P2M_GlobalTheory_HCXi_Poisson_sqLen_nonneg__07c3bb508e83
-- name    : P2M_GlobalTheory_HCXi_Poisson_sqLen_nonneg__07c3bb508e83
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:18.220735+00:00
-- url     : https://prove2.me/theorems/33adfe88-5e8e-5619-a9d6-dd6becf73607
-- title:
--   P2 M Global Theory HCXi Poisson sq Len nonneg  07c3bb508e83: P2 M Global Theory HCXi Poisson sq Len nonneg  07c3bb508e83
-- statement:
--   The P2 M Global Theory HCXi Poisson sq Len nonneg  07c3bb508e83 construction uses the P2 M Global Theory HCXi Poisson sq Len nonneg  07c3bb508e83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L76-L77

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasurePosRank
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_9a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryOfGramEq
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.Poisson

theorem P2M_GlobalTheory_HCXi_Poisson_sqLen_nonneg__07c3bb508e83 {n : ℕ} (v : Fin n → ℂ) : 0 ≤ sqLen v := by sorry

alias «GlobalTheory».«HCXi».«Poisson».«sqLen_nonneg'» := P2M_GlobalTheory_HCXi_Poisson_sqLen_nonneg__07c3bb508e83
