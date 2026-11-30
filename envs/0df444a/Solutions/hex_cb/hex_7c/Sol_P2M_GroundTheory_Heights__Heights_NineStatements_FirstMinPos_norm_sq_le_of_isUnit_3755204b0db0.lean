-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_norm_sq_le_of_isUnit_3755204b0db0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:56.2918+00:00
-- url     : https://prove2.me/submissions/91d247bd-4c04-44b4-b953-7b70164904ec

import Mathlib
import Definitions.hex_6e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsMeanLogPlus
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
theorem _root_.solution {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P.det) (w : Fin N → ℂ) (b : Fin N) :
    ‖w b‖ ^ 2 ≤ (∑ a, ‖P b a‖ ^ 2) * ∑ a, ‖(P⁻¹ *ᵥ w) a‖ ^ 2 := by
  have hw : P *ᵥ (P⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec]
  have h1 : ‖w b‖ ≤ ∑ a, ‖P b a‖ * ‖(P⁻¹ *ᵥ w) a‖ := by
    calc ‖w b‖ = ‖(P *ᵥ (P⁻¹ *ᵥ w)) b‖ := by rw [hw]
      _ = ‖∑ a, P b a * (P⁻¹ *ᵥ w) a‖ := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ a, ‖P b a * (P⁻¹ *ᵥ w) a‖ := norm_sum_le _ _
      _ = ∑ a, ‖P b a‖ * ‖(P⁻¹ *ᵥ w) a‖ := by simp
  calc ‖w b‖ ^ 2 ≤ (∑ a, ‖P b a‖ * ‖(P⁻¹ *ᵥ w) a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
end GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
