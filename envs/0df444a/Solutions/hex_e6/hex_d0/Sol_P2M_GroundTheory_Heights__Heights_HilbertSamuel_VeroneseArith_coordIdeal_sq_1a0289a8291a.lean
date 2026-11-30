-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_coordIdeal_sq_1a0289a8291a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:50:29.395703+00:00
-- url     : https://prove2.me/submissions/530e8c10-8bad-4f91-ba7f-8b10f19a82a3

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
import Theorems.hex_db.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_aeval_sq_c7f338a28cb8
import Theorems.hex_4f.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_coeff_coneMap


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
open Veronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
theorem _root_.solution (D : ℕ) : coordIdeal ℤ (x D ∘ sq D) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun d _ => ?_
  have h1 : aeval (x D ∘ sq D) (homogeneousComponent d f) = 0 := by
    rw [← coeff_coneMap ℤ]
    rw [coordIdeal, RingHom.mem_ker] at hf
    rw [hf, Polynomial.coeff_zero]
  rw [aeval_sq] at h1
  have h2 := IsFractionRing.injective (MvPolynomial (Fin (D + 1)) ℚ) (Fld D) (h1.trans (map_zero _).symm)
  have h3 := MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (h2.trans (map_zero _).symm)
  exact (expand_eq_zero two_pos).mp h3
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
