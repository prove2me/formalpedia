-- Prove2me | Theorems.hex_23.hex_a0.Thm_GlobalTheory_HCXi_Poisson_exists_translate
-- name    : GlobalTheory.HCXi.Poisson.exists_translate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:05:50.565827+00:00
-- url     : https://prove2.me/theorems/23a0991a-3f19-4abf-8f27-217110bbb965
-- title:
--   Poisson: exists translate
-- statement:
--   The Poisson construction uses the exists translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L113-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L113-L139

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

theorem GlobalTheory.HCXi.Poisson.exists_translate {k r : ℕ} {x v : Fin (2 * r + k + 1) → ℂ} (hx0 : herm (Hpk k r) x x = 0)
    (hx1 : sqLen x = 1) (hv0 : herm (Hpk k r) v v = 0) :
    ∃ κ ∈ Kset k r, ∃ c : ℂ, Complex.normSq c = sqLen v ∧ v = c • (κ *ᵥ x) := by sorry
