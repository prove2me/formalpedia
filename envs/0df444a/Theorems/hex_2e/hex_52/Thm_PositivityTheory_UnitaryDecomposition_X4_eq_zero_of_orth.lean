-- Prove2me | Theorems.hex_2e.hex_52.Thm_PositivityTheory_UnitaryDecomposition_X4_eq_zero_of_orth
-- name    : PositivityTheory.UnitaryDecomposition.X4.eq_zero_of_orth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:14:12.114842+00:00
-- url     : https://prove2.me/theorems/2e52ac71-b79a-5a69-ab8f-9dd8d84c99c6
-- title:
--   X4: eq zero of orth
-- statement:
--   The X4 construction uses the eq zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/UnitaryMatrixCoefficientDecay.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/UnitaryMatrixCoefficientDecay.lean#L25-L31

import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_64.hex_48.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_UnitaryMatrixCoefficientDecay
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  {σ : Γ → (A →L[ℂ] A)}
variable [MeasurableSpace Γ] {ν : Measure Γ} {d : ℝ}

theorem PositivityTheory.UnitaryDecomposition.X4.eq_zero_of_orth (hd : IsFd ν σ d) {w u : A} (hw : w ≠ 0) (hu : ∀ g, ⟪u, σ g w⟫_ℂ = 0) : u = 0 := by sorry
