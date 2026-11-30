-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_monomial_330ec8b3d1ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:17:38.564639+00:00
-- url     : https://prove2.me/submissions/8cc1741d-569d-4de0-a7bc-f6f7c4b03a82

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
theorem _root_.solution (e : (Σ k, ι k) →₀ ℕ) (r : ℤ) :
    IsMultiHomog (monomial e r : MRing ι) (fun k => ∑ i, e ⟨k, i⟩) := by
  classical
  intro m hm k
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
