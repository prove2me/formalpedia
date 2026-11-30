-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_continuousOn_a409454ac6e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:30.271868+00:00
-- url     : https://prove2.me/submissions/1b2fc2ae-7e00-47d5-b92a-fb93eb885ee2

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_f1.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_h_continuousOn_d24b465888e6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) (f : MRing ι) (n : ℕ) :
    ContinuousOn (fun z => ‖eval z (map (Int.castRingHom ℂ) f)‖ / d.A.h z ^ n)
      {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} :=
  (continuous_norm.comp (MvPolynomial.continuous_eval _)).continuousOn.div ((h_continuousOn d).pow n)
    fun z hz => pow_ne_zero _ (d.A.pos z hz).ne'
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
