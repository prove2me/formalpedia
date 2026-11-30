-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.closure_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:06:06.615729+00:00
-- url     : https://prove2.me/submissions/b91fa28b-c673-429f-9735-810aa27db73a

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
theorem _root_.solution [CompleteSpace H] (D : H →L[ℝ] H) (W : Submodule ℝ H)
    (hker : ∀ u, ⟪D u, u⟫_ℝ = 0 → u ∈ W) (hr : ∀ x, 3 / 5 * ‖D x‖ ^ 2 ≤ ⟪D (D x), D x⟫_ℝ)
    (z : H) (hz : z ∈ Wᗮ) : 3 / 5 * ‖z‖ ^ 2 ≤ ⟪D z, z⟫_ℝ := by
  have hle : (LinearMap.range (D : H →ₗ[ℝ] H))ᗮ ≤ W := by
    intro u hu
    apply hker
    exact (Submodule.mem_orthogonal _ _).1 hu (D u) (LinearMap.mem_range_self (D : H →ₗ[ℝ] H) u)
  have hz' : z ∈ (LinearMap.range (D : H →ₗ[ℝ] H)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le hle hz
  have hcl : IsClosed {y : H | 3 / 5 * ‖y‖ ^ 2 ≤ ⟪D y, y⟫_ℝ} :=
    isClosed_le (by fun_prop) (D.continuous.inner continuous_id)
  have hsub : ((LinearMap.range (D : H →ₗ[ℝ] H) : Submodule ℝ H) : Set H) ⊆ {y : H | 3 / 5 * ‖y‖ ^ 2 ≤ ⟪D y, y⟫_ℝ} := by
    rintro _ ⟨x, rfl⟩
    exact hr x
  have : z ∈ closure ((LinearMap.range (D : H →ₗ[ℝ] H) : Submodule ℝ H) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hz'
  exact closure_minimal hsub hcl this
end PositivityTheory.KB.SpectralGap.HilbertPairing
