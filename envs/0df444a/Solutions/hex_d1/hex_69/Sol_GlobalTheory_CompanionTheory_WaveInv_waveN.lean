-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveInv.waveN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:33:00.852066+00:00
-- url     : https://prove2.me/submissions/84c929c3-d4f5-4ccc-bb4b-cb848222b28c

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_ad.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsWaveTranslateSub
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_CompanionTheory_WaveInv_gls_mul
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_CompanionTheory_WaveInv_gls_val
import Theorems.hex_09.hex_0a.Thm_GlobalTheory_CompanionTheory_WaveInv_isWave_translate_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveInv
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveInv
theorem _root_.solution : PositivityTheory.RgBcC.VC.WaveN := by
  intro hEx hSp hG n E W₁ W₂ f hf hN
  obtain ⟨u, hu, h0⟩ := hEx n E f hf
  refine ⟨u, hu, h0, fun t v hv x hx => ?_⟩
  obtain ⟨c, hc⟩ := hSp n
  have hvG := gls_val v
  have hz := hc E _ (isWave_translate_sub hG hu hvG) t x hx fun y hy _ => by
    have hxy := gls_mul hx hy
    rw [h0 _ (gls_mul hvG hxy), h0 _ hxy, hN v hv _ hxy, sub_self]
  exact sub_eq_zero.mp hz
end GlobalTheory.CompanionTheory.WaveInv
