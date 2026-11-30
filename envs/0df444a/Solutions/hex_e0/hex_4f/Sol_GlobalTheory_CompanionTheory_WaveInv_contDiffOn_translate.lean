-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveInv.contDiffOn_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:07:12.194721+00:00
-- url     : https://prove2.me/submissions/47e6dcc5-d079-47f8-873b-3d49d83e20c2

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_ad.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsWaveTranslateSub
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_CompanionTheory_WaveInv_gls_mul
import Theorems.hex_6b.hex_51.Thm_GlobalTheory_CompanionTheory_WaveInv_contDiff_mulLeft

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
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : Mat n → V}
    (hf : ContDiffOn ℝ ∞ f (GLs n)) {h : Mat n} (hh : h ∈ GLs n) :
    ContDiffOn ℝ ∞ (fun y => f (h * y)) (GLs n) :=
  hf.comp (contDiff_mulLeft h).contDiffOn fun _ hy => gls_mul hh hy
end GlobalTheory.CompanionTheory.WaveInv
