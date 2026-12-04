-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest.continuous_vH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:53:56.691194+00:00
-- url     : https://prove2.me/submissions/ac744dc3-d17b-4de1-9643-e7a52aa1097f

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_13.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuous
import Theorems.hex_6c.hex_48.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_continuousOn_vH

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
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
theorem _root_.solution {K A : Type} [TopologicalSpace K] [TopologicalSpace A] {a s : A → K}
    {Y : A → Fin M → K} (ha : Continuous a) (hs : Continuous s) (hY : Continuous Y) :
    Continuous (fun p => vH (a p) (s p) (Y p)) :=
  continuousOn_univ.1 (continuousOn_vH ha.continuousOn hs.continuousOn hY.continuousOn)
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
