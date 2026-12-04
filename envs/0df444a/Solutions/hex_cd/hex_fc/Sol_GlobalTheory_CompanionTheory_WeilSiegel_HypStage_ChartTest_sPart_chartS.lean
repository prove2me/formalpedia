-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest.sPart_chartS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:34:02.144487+00:00
-- url     : https://prove2.me/submissions/1b43eb36-85b0-4757-94e8-79fcd9ce4ee5

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_13.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuous
import Theorems.hex_12.hex_d4.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_chartS_zero
import Theorems.hex_36.hex_0e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_chartS_succ_one
import Theorems.hex_f8.hex_3e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_aPart_chartS
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_yPart_chartS
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
theorem _root_.solution (hx : IsUnit (x 0 0)) : sPart R σ J (chartS R σ J x a s Y) = s := by
  funext u j
  have hu : u = 0 := Subsingleton.elim _ _
  subst hu
  have hs : IsUnit (sigR R σ (x 0 0)) := hx.map _
  have ha := aPart_chartS (R := R) (σ := σ) (J := J) (a := a) (s := s) (Y := Y) hx
  have hy := yPart_chartS (R := R) (σ := σ) (J := J) (a := a) (s := s) (Y := Y) hx
  show sigR R σ (chartS R σ J x a s Y 0 0) * (chartS R σ J x a s Y j.succ 1 -
      aPart (chartS R σ J x a s Y) 0 j * chartS R σ J x a s Y 0 1) +
      tHalf R σ J (chartS R σ J x a s Y 0) * aPart (chartS R σ J x a s Y) 0 j +
      hR R σ J (tailH (chartS R σ J x a s Y 0)) (yPart (chartS R σ J x a s Y) j) +
      tHalf R σ J (chartS R σ J x a s Y 0) * aPart (chartS R σ J x a s Y) 0 j = s 0 j
  rw [ha, hy, chartS_succ_one, chartS_zero, add_sub_cancel_left, ← mul_assoc, Ring.mul_inverse_cancel _ hs, one_mul]
  ring
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
