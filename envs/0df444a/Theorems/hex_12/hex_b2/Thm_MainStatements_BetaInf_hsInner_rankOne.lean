-- Prove2me | Theorems.hex_12.hex_b2.Thm_MainStatements_BetaInf_hsInner_rankOne
-- name    : MainStatements.BetaInf.hsInner_rankOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:22:58.583857+00:00
-- url     : https://prove2.me/theorems/12b295f7-4132-48f9-b769-5da05c04c7af
-- title:
--   Beta Inf: hs Inner rank One
-- statement:
--   The Beta Inf construction uses the hs Inner rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BetaInfinityCoefficients/MatrixCoefficientRankOneSchur.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BetaInfinityCoefficients/MatrixCoefficientRankOneSchur.lean#L106-L122

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem MainStatements.BetaInf.hsInner_rankOne (A : Wp →L[ℂ] Wp) (A' : Wq →L[ℂ] Wq) (a : Wp) (a' : Wq) (x y : ℂ) (c : ℝ) :
    B.hsInner (A.comp (((c : ℂ) • (innerSL ℂ a').smulRight (x • a)).comp A'))
        ((c : ℂ) • (innerSL ℂ a').smulRight (y • a)) =
      (c : ℂ) ^ 2 * (x * star y) * (⟪a, A a⟫_ℂ * ⟪a', A' a'⟫_ℂ) := by sorry
