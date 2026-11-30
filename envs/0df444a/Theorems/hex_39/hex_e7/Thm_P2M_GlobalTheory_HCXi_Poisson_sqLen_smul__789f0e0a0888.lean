-- Prove2me | Theorems.hex_39.hex_e7.Thm_P2M_GlobalTheory_HCXi_Poisson_sqLen_smul__789f0e0a0888
-- name    : P2M_GlobalTheory_HCXi_Poisson_sqLen_smul__789f0e0a0888
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:03:58.831586+00:00
-- url     : https://prove2.me/theorems/39e72cff-c608-5899-a645-bfd7010ab98a
-- title:
--   P2 M Global Theory HCXi Poisson sq Len smul  789f0e0a0888: P2 M Global Theory HCXi Poisson sq Len smul  789f0e0a0888
-- statement:
--   The P2 M Global Theory HCXi Poisson sq Len smul  789f0e0a0888 construction uses the P2 M Global Theory HCXi Poisson sq Len smul  789f0e0a0888 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L84-L85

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

theorem P2M_GlobalTheory_HCXi_Poisson_sqLen_smul__789f0e0a0888 {n : ℕ} (c : ℂ) (v : Fin n → ℂ) : sqLen (c • v) = Complex.normSq c * sqLen v := by sorry

alias «GlobalTheory».«HCXi».«Poisson».«sqLen_smul'» := P2M_GlobalTheory_HCXi_Poisson_sqLen_smul__789f0e0a0888
