-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.alg_dlog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:23:08.91785+00:00
-- url     : https://prove2.me/submissions/3e764e54-093e-4b89-9989-520c9a443dd5

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {R S : Type} [CommRing R] [CommRing S] (r : R →+* S) (e : S)
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution (he : e * e = 0) (inj : ∀ a b a' b', r a + e * r b = r a' + e * r b' → a = a' ∧ b = b')
    {a β a' β' G c H φ : R} (ha : IsUnit a) (hG : IsUnit G) (hH : IsUnit H)
    (h : (r a + e * r (a * β)) * r G * (r H + e * r (H * φ)) =
      (r G + e * r (G * c)) * r H * (r a' + e * r (a' * β'))) : β + φ = c + β' := by
  obtain ⟨h₁, h₂⟩ := inj (a * G * H) (a * G * H * (β + φ)) (a' * G * H) (a' * G * H * (c + β')) (by
    simp only [map_mul, map_add] at h ⊢
    linear_combination h - (r a * r β * r G * r H * r φ - r G * r c * r H * r a' * r β') * he)
  rw [← h₁] at h₂
  exact ((ha.mul hG).mul hH).mul_left_cancel h₂
end GlobalTheory.KS.AdjDlog
