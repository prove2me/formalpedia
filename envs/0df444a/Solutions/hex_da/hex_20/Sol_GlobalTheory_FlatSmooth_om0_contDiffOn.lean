-- Prove2me | solution 1 for GlobalTheory.FlatSmooth.om0_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:50.241868+00:00
-- url     : https://prove2.me/submissions/b3893872-bc20-4a6b-9db8-6fbc14567077

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Theorems.hex_2e.hex_75.Thm_GlobalTheory_FlatSmooth_comp_eq_half
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_FlatSmooth_isOpen_cov
import Theorems.hex_21.hex_1a.Thm_GlobalTheory_FlatSmooth_contDiffOn_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.FlatSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) : ContDiffOn ℝ ∞ (om0 τ) (cov B g) := by
  have hdf : ContDiffOn ℝ ∞ (dflat τ) (cov B g) :=
    (contDiffOn_flat hτ).fderiv_of_isOpen (isOpen_cov hτ) (by simp)
  have e : om0 τ = fun P => (1 / 2 : ℝ) • quadCL g (Pt E g) (dflat τ P) (dflat τ P) := by
    funext P
    exact comp_eq_half g (dflat τ P)
  rw [e]
  exact (((quadCL g (Pt E g)).contDiff.comp_contDiffOn hdf).clm_apply hdf).const_smul _
end GlobalTheory.FlatSmooth
