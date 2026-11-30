-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.laurent_coordinate_embedding_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:39:34.058008+00:00
-- url     : https://prove2.me/submissions/2430fcb5-bdfa-4981-a3f3-ea2b075bfa28

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_1f.hex_f5.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_glCoordMap_algebraMap_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution : Function.Injective (glCoordRingMap R0 n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (genMat R0 n).det) x
  have h1 := IsLocalization.mk'_spec (GLCoord R0 n) a s
  have h2 := congrArg (glCoordRingMap R0 n) h1
  rw [map_mul, hx, zero_mul, glCoordMap_algebraMap_eq] at h2
  have hdet : (genMat K0 n).det ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin n) K0
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n × Fin n) K0) (GLCoord K0 n)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hdet)
  have h3 : polyRingMap R0 n a = 0 := hinj (by rw [← h2, map_zero])
  have h4 : a = 0 := MvPolynomial.map_injective _ (IsFractionRing.injective R0 K0) (by rw [map_zero]; exact h3)
  rw [h4, IsLocalization.mk'_zero]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
