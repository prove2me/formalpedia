-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.wv_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:09:47.757551+00:00
-- url     : https://prove2.me/submissions/83136082-3ac9-4c40-aaa6-bb8d3eaa439c

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_CompanionTheory_WaveCurve_chj_hasDerivAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (c : ℝ) (N j : ℕ) (t y : ℝ) :
    HasDerivAt (fun τ : ℝ => wv c N j τ y) (wv c N (j + 1) t y) t :=
  (chj_hasDerivAt j t y).const_mul _
end GlobalTheory.CompanionTheory.WaveCurve
