-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.alt_star_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:00.834125+00:00
-- url     : https://prove2.me/submissions/aed588aa-babb-48c3-97e4-aff67c83de20

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_a7.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvAltA
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hπ : ∀ g x, ‖π g x‖ = ‖x‖) (g : G) : star (π g) = π g⁻¹ := by
  have hin : ∀ x y, inner ℂ (π g x) (π g y) = inner ℂ x y := fun x y =>
    LinearIsometry.inner_map_map ⟨(π g : H →ₗ[ℂ] H), hπ g⟩ x y
  have h1 : star (π g) * π g = 1 := by
    ext x
    refine ext_inner_left ℂ fun v => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hin, ContinuousLinearMap.one_apply]
  calc star (π g) = star (π g) * (π g * π g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = π g⁻¹ := by rw [← mul_assoc, h1, one_mul]
end DiscreteGroups.sglob.LConv
