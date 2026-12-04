-- Prove2me | Theorems.hex_1a.hex_67.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Weyl_finite_bound
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Weyl.finite_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:28:17.550779+00:00
-- url     : https://prove2.me/theorems/1a67da07-8eed-5a5c-8ba3-d567152c2272
-- title:
--   Weyl: finite bound
-- statement:
--   The Weyl construction uses the finite bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLocalOrbitalIntegralBounded.lean#L36-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLocalOrbitalIntegralBounded.lean#L36-L182

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatTuple
import Definitions.hex_a2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SchwartzBruhatEqSumPure
import Definitions.hex_2f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussSumQuadraticCharacterBoundStatement
import Definitions.hex_94.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussSumFiniteAverageBoundStatement
import Definitions.hex_cf.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeLevelOpenCompactStatement
import Definitions.hex_8d.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeLevelsNeighbourhoodBasisStatement
import Definitions.hex_ed.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhaseCocycleBimultiplicativeStatement
import Definitions.hex_4f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhaseContinuousUnitaryStatement
import Definitions.hex_3d.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingBiadditiveStatement
import Definitions.hex_02.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualDenominatorBoundedStatement
import Definitions.hex_b6.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalCharacterKernelScalingStatement
import Definitions.hex_db.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingOnRationalTupleFormulaStatement
import Definitions.hex_95.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalTupleInLatticeLevelStatement
import Definitions.hex_33.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisjointTranslatesVolumeBoundStatement
import Definitions.hex_b8.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaConjInvariantStatement
import Definitions.hex_c4.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaPosIndexStatement
import Definitions.hex_d0.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLocalOrbitalIntegralBounded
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Weyl
open GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Dec
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Weyl.finite_bound : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ (n : ℕ) (ψ : AddChar (AF F) ℂ), IsCharAF F ψ →
    ∀ μ : Measure (Fin n → Fin M → Af F ⊗[F] E), μ.IsAddHaarMeasure →
    ∀ Q : (Fin n → Fin M → Af F ⊗[F] E) → ℂ, IsSB Q →
    ∃ (C : ℝ) (t : F), t ≠ 0 ∧ ∀ c : hermE σ n,
      ‖starLoc (Af F) σ J (psiFin F ψ) μ Q (hermIn (Af F) σ n c)‖ ≤
        C * (delta (t • c).1 : ℝ) ^ (-((M : ℝ) / 2)) := by sorry
