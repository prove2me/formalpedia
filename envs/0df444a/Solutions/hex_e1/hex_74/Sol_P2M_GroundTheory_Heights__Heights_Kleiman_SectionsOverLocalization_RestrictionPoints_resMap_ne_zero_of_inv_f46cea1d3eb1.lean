-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_resMap_ne_zero_of_inv_f46cea1d3eb1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:14:56.14156+00:00
-- url     : https://prove2.me/submissions/f3de2c7a-11c3-4f60-b51e-4ec60d7391af

import Mathlib
import Definitions.hex_43.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
import Theorems.hex_bd.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_eq_zero_iff_9d241324e3c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts modVec resImage residue ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
variable (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
theorem _root_.solution {x : Ω} (hx : x ∈ locIn (chartRingOver S y c) p) (hx0 : x ≠ 0)
    (hxi : x⁻¹ ∈ locIn (chartRingOver S y c) p) : resMap y c p ⟨x, hx⟩ ≠ 0 := by
  rw [Ne, resMap_eq_zero_iff, not_not]
  exact IsUnit.of_mul_eq_one (⟨x⁻¹, hxi⟩ : locIn (chartRingOver S y c) p)
    (Subtype.ext (mul_inv_cancel₀ hx0))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
