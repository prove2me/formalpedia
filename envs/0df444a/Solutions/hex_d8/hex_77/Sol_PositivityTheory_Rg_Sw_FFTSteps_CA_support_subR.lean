-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.support_subR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:17.128153+00:00
-- url     : https://prove2.me/submissions/7a765497-9859-4922-a5bb-044061bfa6de

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_d9.hex_c0.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mem_D
import Theorems.hex_e0.hex_90.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_le_sum_fs
import Theorems.hex_b1.hex_d7.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_totalDegree_subR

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
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) (P : PX m n) : (subR u P).support ⊆ D m n P.totalDegree := by
  intro t ht
  refine mem_D fun v => (le_sum_fs t v).trans ((le_totalDegree ht).trans (totalDegree_subR u P))
end PositivityTheory.Rg.Sw.FFTSteps.CA
