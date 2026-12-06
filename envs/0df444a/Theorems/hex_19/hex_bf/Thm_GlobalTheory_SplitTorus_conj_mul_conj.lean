-- Prove2me | Theorems.hex_19.hex_bf.Thm_GlobalTheory_SplitTorus_conj_mul_conj
-- name    : GlobalTheory.SplitTorus.conj_mul_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:16:08.217387+00:00
-- url     : https://prove2.me/theorems/19bff9c4-0113-528b-a094-854b5fe8bd12
-- title:
--   Split Torus: conj mul conj
-- statement:
--   The Split Torus construction uses the conj mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L153-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L153-L160

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_6f.hex_27.Thm_Formalism_HC_HostRaw_conj_mul_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.SplitTorus.conj_mul_conj {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (d d' : Fin n → ℂ)
    (hdd : ∀ a, d a * d' a = 1) : (P * diagonal d * P⁻¹) * (P * diagonal d' * P⁻¹) = 1 := by sorry
