-- Prove2me | Theorems.hex_3a.hex_e3.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_continuous_tHalf
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest.continuous_tHalf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:21:01.070579+00:00
-- url     : https://prove2.me/theorems/3ae38592-04ac-550e-a614-0ab46f2de3b0
-- title:
--   Chart Test: continuous t Half
-- statement:
--   The Chart Test construction uses the continuous t Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartCompactSupportContinuous.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartCompactSupportContinuous.lean#L107-L110

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_13.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
  {σ : E →ₐ[F] E} {M n : ℕ} {J : Matrix (Fin M) (Fin M) E}

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest.continuous_tHalf [IsTopologicalRing (R ⊗[F] E)] (hsig : Continuous (sigR R σ)) {A : Type}
    [TopologicalSpace A] {u : A → Fin (M + 2) → R ⊗[F] E} (hu : Continuous u) :
    Continuous fun p => tHalf R σ J (u p) := by sorry
