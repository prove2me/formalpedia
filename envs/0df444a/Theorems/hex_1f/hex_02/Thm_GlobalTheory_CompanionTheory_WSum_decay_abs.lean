-- Prove2me | Theorems.hex_1f.hex_02.Thm_GlobalTheory_CompanionTheory_WSum_decay_abs
-- name    : GlobalTheory.CompanionTheory.WSum.decay_abs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:36:55.285447+00:00
-- url     : https://prove2.me/theorems/1f025406-d55b-5d97-9e52-e1c2cd6da7c2
-- title:
--   WSum: decay abs
-- statement:
--   The WSum construction uses the decay abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinCoefficientsSummable.lean#L128-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinCoefficientsSummable.lean#L128-L149

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRs
import Definitions.hex_6b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralContinuousStatement
import Definitions.hex_69.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLocallySummableBoundStatement
import Definitions.hex_c2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLatticeStatement
import Definitions.hex_24.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOfLatticeDecayStatement
import Definitions.hex_99.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierOneParameterIntegralStatement
import Definitions.hex_26.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierParameterDerivativeStatement
import Definitions.hex_15.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartzStatement
import Definitions.hex_97.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperateStatement
import Definitions.hex_59.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAlongOneParameterPathStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectivePairingFiniteFamilyStatement
import Definitions.hex_07.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMultiplePathTrivialCharacterStatement
import Definitions.hex_63.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaarStatement
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_9f.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinCoefficientsSummable
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WSum
variable {D : D7} {r : ℕ}

theorem GlobalTheory.CompanionTheory.WSum.decay_abs {Φ ι : Type} {d : ℕ} (S : Set Φ) (w : Φ → ι → ℂ) (T : Fin d → Φ → Φ) (f : Fin d → ι → ℝ)
    (hb : ∀ φ ∈ S, ∃ C, ∀ i, ‖w φ i‖ ≤ C) (hS : ∀ k, ∀ φ ∈ S, T k φ ∈ S)
    (hR : ∀ k, ∀ φ ∈ S, ∀ i, w (T k φ) i = (f k i : ℂ) * w φ i) (s : Finset (Fin d)) :
    ∀ φ ∈ S, ∃ C, ∀ i, ‖w φ i‖ * ∏ k ∈ s, (1 + f k i ^ 2) ≤ C := by sorry
