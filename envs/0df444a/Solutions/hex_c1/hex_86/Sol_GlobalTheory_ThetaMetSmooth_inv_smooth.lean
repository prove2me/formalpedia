-- Prove2me | solution 1 for GlobalTheory.ThetaMetSmooth.inv_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:40:46.062783+00:00
-- url     : https://prove2.me/submissions/23d5ff34-2afa-410b-baa8-552218f8a1bf

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Theorems.hex_9d.hex_e4.Thm_P2M_GlobalTheory_ThetaMetSmooth_contDiffOn_inv_entry__a12694f99396
import Theorems.hex_30.hex_36.Thm_GlobalTheory_ThetaMetSmooth_im_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.ThetaMetSmooth
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) (i j : Fin g) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => ((τ P.1).map Complex.im)⁻¹ i j) (cov B g) :=
  contDiffOn_inv_entry' (im_smooth hτ) (fun P hP => (hτ.2.2 _ hP.1).2.det_pos.ne') i j
end GlobalTheory.ThetaMetSmooth
