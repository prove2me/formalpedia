-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_iff_e36aae3b9b6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:08:51.929644+00:00
-- url     : https://prove2.me/submissions/9f83faee-35b2-4b06-8d89-68a2cd94d487

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_8d.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_weight_one_eq_a14e24e9f5ab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
omit [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.IntegralCoordinateChange
theorem _root_.solution (f : MRing (dualBlocks T)) (d : Unit → ℕ) :
    Geo.IsMultiHomog f d ↔ f.IsHomogeneous (d ()) := by
  constructor
  · intro h m hm
    rw [weight_one_eq]
    exact h m (mem_support_iff.mpr hm) ()
  · intro h m hm k
    obtain ⟨⟩ := k
    rw [← weight_one_eq]
    exact h (mem_support_iff.mp hm)
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
