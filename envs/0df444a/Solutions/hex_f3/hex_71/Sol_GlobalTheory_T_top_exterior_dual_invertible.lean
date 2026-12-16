-- Prove2me | solution 1 for GlobalTheory.T.top_exterior_dual_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:00:43.633017+00:00
-- url     : https://prove2.me/submissions/8bf1422a-e9a6-488c-9349-9833072c13b3

import Mathlib
import Definitions.hex_03.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopExteriorDualInvertible
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopExteriorDualInvertibleStatement
import Theorems.hex_ae.hex_ee.Thm_GlobalTheory_InvertibleTopExteriorPower_invertible_alternatingMap_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (n : ℕ), (∀ p, Module.rankAtStalk (R := R) M p = n) → Module.Invertible R (M [⋀^Fin n]→ₗ[R] R) := by
  first | exact @GlobalTheory.InvertibleTopExteriorPower.invertible_alternatingMap_top | exact GlobalTheory.InvertibleTopExteriorPower.invertible_alternatingMap_top | (intros; apply GlobalTheory.InvertibleTopExteriorPower.invertible_alternatingMap_top <;> assumption)
end _root_.GlobalTheory.T
