-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.mom_R_subR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:06:39.97982+00:00
-- url     : https://prove2.me/submissions/878f71d4-9796-4208-b842-18af12f331db

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_dd.hex_19.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_unitary_of_mem
import Theorems.hex_f0.hex_68.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_inv_act
import Theorems.hex_60.hex_e2.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_eq
import Theorems.hex_27.hex_11.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_subR
import Theorems.hex_6f.hex_c8.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mom_subR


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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {c : ℝ} {w : Matrix (Fin m) (Fin m) ℂ} (hw : w ∈ Formalism.REAL.Kset ε) {R : PX m n}
    (hR : R ∈ Algebra.adjoin ℂ (Set.range fun ij : Fin n × Fin n => (Qp ε ij.1 ij.2 : PX m n))) (P : PX m n) :
    mom c (R * subR w P) = mom c (R * P) := by
  have h : mom c (R * subR w P) = mom c (subR w (R * P)) := by
    unfold mom
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [evX_subR]
    have : evX (R * subR w P) x = evX (R * P) (act w x) := by
      simp only [evX_eq, map_mul] at *
      rw [← evX_eq, ← evX_eq, ← evX_eq, ← evX_eq, evX_subR, evX_inv_act ε hw hR]
    rw [this]
  rw [h, mom_subR w (unitary_of_mem ε hw)]
end PositivityTheory.Rg.Sw.FFTSteps.CA
