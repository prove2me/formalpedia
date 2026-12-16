-- Prove2me | Theorems.hex_12.hex_f4.Thm_GlobalTheory_T_siegel_eisenstein_coefficients_summable
-- name    : GlobalTheory.T.siegel_eisenstein_coefficients_summable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:38:03.702314+00:00
-- url     : https://prove2.me/theorems/12f494e7-b0ac-5642-ad09-50669cadf19d
-- title:
--   T: siegel eisenstein coefficients summable
-- statement:
--   The T construction uses the siegel eisenstein coefficients summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinCoefficientsSummableStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinCoefficientsSummableStatement.lean#L11-L12

import Mathlib
import Definitions.hex_9f.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinCoefficientsSummable
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_29.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinCoefficientsSummableStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_eisenstein_coefficients_summable : ∀ (D : D7) (r : ℕ) (V : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (μ : Measure (Mx D V.rank r)) (lam : Measure (hermA D r)) (𝓖 : Set (hermA D r)) (φ : Mx D V.rank r → ℂ), 2 * r < V.rank → IsCharAF D.host.F ψ → IsInfFam θ → (∃ 𝓕, IsCovolOne (ratMx D V.rank r) μ 𝓕) → IsCovolOneH lam 𝓖 → φ ∈ schwartzA θ V.rank r → Summable (fun β : HermE D r => W ψ V μ lam φ β) := by sorry
