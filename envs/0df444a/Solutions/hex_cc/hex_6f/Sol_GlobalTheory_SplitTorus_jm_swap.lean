-- Prove2me | solution 1 for GlobalTheory.SplitTorus.jm_swap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:05:53.668429+00:00
-- url     : https://prove2.me/submissions/8fec6dcb-1d35-4bf0-8c81-ae7ba4bd8e24

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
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
theorem solution {M K : Matrix (Fin n) (Fin n) ℂ} (hK : Kᴴ * Jm ε * K = Jm ε) (hKM : K * M = 1) :
    Jm ε * M = Kᴴ * Jm ε := by
  calc Jm ε * M = Kᴴ * Jm ε * K * M := by rw [hK]
    _ = Kᴴ * Jm ε * (K * M) := by simp only [Matrix.mul_assoc]
    _ = Kᴴ * Jm ε := by rw [hKM, Matrix.mul_one]
