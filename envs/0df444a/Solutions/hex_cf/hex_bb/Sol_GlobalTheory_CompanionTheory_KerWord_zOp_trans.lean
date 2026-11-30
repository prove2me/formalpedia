-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerWord.zOp_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:30:57.574132+00:00
-- url     : https://prove2.me/submissions/206355c6-4d95-4076-a841-1ac5fed938e3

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
namespace GlobalTheory.CompanionTheory.KerWord
theorem _root_.solution (hR : RCalc) {a b : Mat n} (ha : a ∈ GLs n) (hb : b ∈ GLs n) (w : List (Bool × ℕ)) {f : Mat n → W}
    (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n} (hg : g ∈ GLs n) :
    zOp w (fun y => f (a * y * b)) g = zOp w f (a * g * b) := by
  induction w generalizing g with
  | nil => rfl
  | cons p w ih =>
    have e : Set.EqOn (zOp w fun y => f (a * y * b)) (fun y => zOp w f (a * y * b)) (GLs n) := fun y hy => ih hy
    have hZ := (good_zOp hR w).1 f hf
    have hZ' : ContDiffOn ℝ ∞ (fun y => zOp w f (y * b)) (GLs n) :=
      hZ.comp (mulR b).contDiff.contDiffOn (mapsTo_mulR hb)
    show gel p.1 p.2 (zOp w fun y => f (a * y * b)) g = gel p.1 p.2 (zOp w f) (a * g * b)
    rw [(good_gel hR p.1 p.2).2.2 _ _ e hg]
    rw [gel_left p.1 p.2 ha (f := fun y => zOp w f (y * b)) hZ' hg]
    exact gel_right p.1 p.2 hb hZ (mul_mem ha hg)
end GlobalTheory.CompanionTheory.KerWord
