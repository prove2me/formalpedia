-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest.yPart_chartS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:55:48.462439+00:00
-- url     : https://prove2.me/submissions/d428bea2-4d52-4b1a-8ef8-8c629ba55e22

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_13.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuous
import Theorems.hex_12.hex_d4.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_chartS_zero
import Theorems.hex_89.hex_c6.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_chartS_succ_zero
import Theorems.hex_ed.hex_b6.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_chartS_succ_rest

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
variable (σ : E →ₐ[F] E) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E) (x : Fin 1 → Fin (M + 2) → R ⊗[F] E)
  (a s : Fin 1 → Fin n → R ⊗[F] E) (Y : Fin n → Fin M → R ⊗[F] E)
variable {R σ J x a s Y}
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
theorem _root_.solution (hx : IsUnit (x 0 0)) : yPart (chartS R σ J x a s Y) = Y := by
  funext j i
  show chartS R σ J x a s Y j.succ i.succ.succ -
    chartS R σ J x a s Y j.succ 0 * Ring.inverse (chartS R σ J x a s Y 0 0) * chartS R σ J x a s Y 0 i.succ.succ = Y j i
  rw [chartS_succ_rest, chartS_succ_zero, chartS_zero, mul_comm (x 0 0), mul_assoc (a 0 j),
    Ring.mul_inverse_cancel _ hx, mul_one]
  ring
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
