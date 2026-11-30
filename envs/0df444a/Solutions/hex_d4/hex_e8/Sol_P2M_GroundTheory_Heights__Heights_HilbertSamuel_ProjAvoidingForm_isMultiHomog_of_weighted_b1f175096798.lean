-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isMultiHomog_of_weighted_b1f175096798
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:40.192968+00:00
-- url     : https://prove2.me/submissions/c8653e1b-59ad-47cf-8bb1-fd6ab144758b

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
import Theorems.hex_c1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_weight_blockW_cd43838b4b7d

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]
variable [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
theorem _root_.solution {s : MRing ι} {a : K → ℕ}
    (h : ∀ k, IsWeightedHomogeneous (blockW k) s (a k)) : IsMultiHomog s a := by
  intro m hm k
  rw [← weight_blockW]
  exact h k (mem_support_iff.mp hm)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
