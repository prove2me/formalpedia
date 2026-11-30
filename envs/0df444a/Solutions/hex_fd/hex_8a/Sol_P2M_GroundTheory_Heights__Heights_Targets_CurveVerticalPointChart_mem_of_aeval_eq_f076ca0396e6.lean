-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_of_aeval_eq_f076ca0396e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:06:14.264128+00:00
-- url     : https://prove2.me/submissions/f2b42497-e018-4759-88ed-6e19beae19e5

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
import Theorems.hex_41.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_sub_d59299e7f365
import Theorems.hex_6c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_mem_mCoordIdeal_of_aeval_eq_zero_dc89286f7623


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
theorem _root_.solution (y : (Σ k, ι k) → Ω) {W : Ideal (MRing ι)} (hPW : mCoordIdeal y ≤ W)
    {f g : MRing ι} {a a' : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a') (haa : a = a')
    (he : aeval y f = aeval y g) (hfW : f ∈ W) : g ∈ W := by
  subst haa
  have h0 : f - g ∈ mCoordIdeal y :=
    HilbertSamuel.SmallSectionsNonzero.mem_mCoordIdeal_of_aeval_eq_zero y (form_sub hf hg)
      (by rw [map_sub, he, sub_self])
  have h1 := W.sub_mem hfW (hPW h0)
  rwa [sub_sub_cancel] at h1
end GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
