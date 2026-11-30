-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:21:57.695988+00:00
-- url     : https://prove2.me/submissions/da1c21c5-3259-4069-9855-c9006369e03b

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Theorems.hex_f0.hex_1a.Thm_P2M_GroundTheory_Variant__N1_norm_eval_le_of_forall_norm_le_af265dd23aa5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
theorem _root_.solution {z : (Σ k, ι k) → ℂ} {c : ∀ k, ι k} (hz : ∀ k i, ‖z ⟨k, i⟩‖ ≤ ‖z ⟨k, c k⟩‖)
    {G : MRing ι} {δ : K → ℕ} (hG : IsMultiHomog G δ) :
    ‖eval z (map (Int.castRingHom ℂ) G)‖ ≤ coeffNorm G * ∏ k, ‖z ⟨k, c k⟩‖ ^ δ k := by
  first
  | exact @GroundTheory.Variant₂.N1.norm_eval_le_of_forall_norm_le _ _ _ _ _ _ hz _ _ hG
  | exact GroundTheory.Variant₂.N1.norm_eval_le_of_forall_norm_le ..
  | (intros; apply GroundTheory.Variant₂.N1.norm_eval_le_of_forall_norm_le <;> assumption)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
