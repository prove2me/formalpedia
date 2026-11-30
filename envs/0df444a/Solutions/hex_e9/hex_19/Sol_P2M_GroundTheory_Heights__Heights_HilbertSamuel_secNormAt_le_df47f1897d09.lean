-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_le_df47f1897d09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:25:56.720873+00:00
-- url     : https://prove2.me/submissions/69aa47e7-dca1-4473-92c5-c464a690bced

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {c : ℝ} {s : Ω} {z : (Σ k, ι k) → ℂ}
    (hc : 0 ≤ c) (hs : IsBoundedAt y A τ c s z) : secNormAt y A τ s z ≤ c :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hc, hs⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel
