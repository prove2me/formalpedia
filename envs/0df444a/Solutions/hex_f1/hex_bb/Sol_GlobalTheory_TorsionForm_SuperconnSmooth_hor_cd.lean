-- Prove2me | solution 1 for GlobalTheory.TorsionForm.SuperconnSmooth.hor_cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:11:12.266861+00:00
-- url     : https://prove2.me/submissions/30cb53c1-2dc5-46ee-9253-c82d55822100

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Theorems.hex_fd.hex_e9.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_hor_eq
import Theorems.hex_9d.hex_71.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_dtau_cd
import Theorems.hex_99.hex_97.Thm_GlobalTheory_ThetaMetSmooth_smooth_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionForm.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (v : E) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => hor τ P v) (cov B g) := by
  have hflat := (GlobalTheory.ThetaMetSmooth.smooth_main hτ).1
  refine ContDiffOn.congr (f := fun P : Pt E g =>
      (v, fun i => ∑ j, (flat τ P (Sum.inl j) : ℂ) * fderiv ℂ (fun b => τ b j i) P.1 v)) ?_
    fun P hP => hor_eq hτ hP v
  refine contDiffOn_const.prodMk (contDiffOn_pi.2 fun i => ContDiffOn.sum fun j _ => ?_)
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 hflat (Sum.inl j))).mul
    (dtau_cd hτ j i v)
end GlobalTheory.TorsionForm.SuperconnSmooth
