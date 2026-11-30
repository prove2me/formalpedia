-- Prove2me | Theorems.hex_20.hex_e8.Thm_GlobalTheory_CompanionTheory_KerWord_zOp_post
-- name    : GlobalTheory.CompanionTheory.KerWord.zOp_post
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:29:59.208131+00:00
-- url     : https://prove2.me/theorems/20e81092-3470-47a3-9260-a64eaac77cdd
-- title:
--   Ker Word: z Op post
-- statement:
--   The Ker Word construction uses the z Op post property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelWeightFacts.lean#L295-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelWeightFacts.lean#L295-L304

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_af.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelWeightFacts
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_LengthGL_isOpen_GLs
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn
import Theorems.hex_e6.hex_97.Thm_GlobalTheory_CompanionTheory_RCalc_gel_left
import Theorems.hex_76.hex_af.Thm_GlobalTheory_CompanionTheory_RCalc_gel_post
import Theorems.hex_99.hex_64.Thm_GlobalTheory_CompanionTheory_RCalc_gel_right
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_8b.hex_a1.Thm_GlobalTheory_CompanionTheory_RCalc_mapsTo_mulR
import Theorems.hex_b0.hex_7c.Thm_GlobalTheory_CompanionTheory_WaveWords_good_gel
import Theorems.hex_94.hex_36.Thm_GlobalTheory_CompanionTheory_WaveWords_good_zOp
import Theorems.hex_35.hex_77.Thm_GlobalTheory_CompanionTheory_WaveWords_isOpen_GLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerWord
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.RCalc (isOpen_GLs mulL mulR Rd_congr Rd_contDiffOn mapsTo_mulR gel_left gel_right gel_post)
open GlobalTheory.CompanionTheory.WaveWords (good_gel good_zOp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.CompanionTheory.KerWord.zOp_post (hR : RCalc) (L : W →L[ℂ] W) (w : List (Bool × ℕ)) {f : Mat n → W}
    (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n} (hg : g ∈ GLs n) :
    zOp w (fun y => L (f y)) g = L (zOp w f g) := by sorry
