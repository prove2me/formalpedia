-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.cycAvg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:41:14.5822+00:00
-- url     : https://prove2.me/submissions/118b7c82-c9bc-4448-b930-3f3d0f0c9d6e

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_f1.hex_c5.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_avg_inv
import Theorems.hex_1f.hex_e4.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mom_sub
import Theorems.hex_69.hex_19.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mom_avg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps
open CA
namespace PositivityTheory.Rg.Sw.FFTSteps
theorem _root_.solution : CycAvg := by
  intro m n ε c hc P
  refine ⟨avg ε P, ?_, ?_⟩
  · intro u hu hblock
    have hK : u ∈ Formalism.REAL.Kset ε := by
      refine ⟨hu, ?_⟩
      ext a b
      simp only [Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : ε a = ε b
      · rw [h, mul_comm]
      · rw [hblock a b h]; simp
    have hr : u ∈ Set.range (fun k : Formalism.REAL.KG ε => Formalism.REAL.toMK k) := by
      rw [Formalism.REAL.range_toMK]; exact hK
    obtain ⟨kv, hkv⟩ := hr
    change subR u (avg ε P) = avg ε P
    rw [← hkv]
    exact avg_inv ε P kv
  · intro R hR
    rw [mul_sub, mom_sub hc, mom_avg ε hc hR, sub_self]
end PositivityTheory.Rg.Sw.FFTSteps
