-- Prove2me | Theorems.hex_3d.hex_6c.Thm_GlobalTheory_CompanionTheory_RgBase_Theta_map_scal
-- name    : GlobalTheory.CompanionTheory.RgBase.Theta.map_scal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:34.308139+00:00
-- url     : https://prove2.me/theorems/3d6c5f7d-8708-5f57-8915-c4288a132afb
-- title:
--   Theta: map scal
-- statement:
--   The Theta construction uses the map scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIdentityOfLocalDensities.lean#L250-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIdentityOfLocalDensities.lean#L250-L257

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_91.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormula
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_c0.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureIntegralStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_97.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIdentityOfLocalDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBase GlobalTheory.CompanionTheory.RgBase.Theta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {J : Matrix (Fin 1) (Fin 1) E}

theorem GlobalTheory.CompanionTheory.RgBase.Theta.map_scal (hS : Scal) (hcm : IsCMExt F E σ) (hJ : IsHermND σ J) (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R] (hR : IsLocR R)
    {μ : Measure (Fin 1 → Fin 1 → R ⊗[F] E)} {ν : Measure (HermR R σ 1)}
    {m : HermR R σ 1 → Measure (Fin 1 → Fin 1 → R ⊗[F] E)} (hμ : μ.IsAddHaarMeasure) (hν : ν.IsAddHaarMeasure)
    (hfib : IsGramFib R σ J 1 μ ν m) (x : (R ⊗[F] E)ˣ) {n s : R} (hn : n ⊗ₜ[F] (1 : E) = sigR R σ x * x) (hs : IsUnit s)
    {B : Set (Fin 1 → Fin 1 → R ⊗[F] E)} (hB : MeasurableSet B) :
    m (hermScal R σ s) ((fun X a i => (x : R ⊗[F] E) * X a i) ⁻¹' B) = m (hermScal R σ (n * s)) B := by sorry
