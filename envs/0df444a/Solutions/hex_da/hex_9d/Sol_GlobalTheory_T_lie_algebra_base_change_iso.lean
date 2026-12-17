-- Prove2me | solution 1 for GlobalTheory.T.lie_algebra_base_change_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:49:14.348263+00:00
-- url     : https://prove2.me/submissions/b5659f64-fb0c-4efa-94fc-f33361a78f13

import Mathlib
import Definitions.hex_b2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraBaseChangeIso
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraBaseChangeIsoStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_56.hex_33.Thm_GlobalTheory_RealMult_Obj_lieBaseChange_equiv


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
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {X : Obj F 𝔠 (Sp R)} {X' : Obj F 𝔠 (Sp R')}
    {φ : X'.A.left ⟶ X.A.left}, X'.IsPullBy X (spMap (algebraMap R R')) φ →
    ∃ e : R' ⊗[R] X.Lie ≃ₗ[R'] X'.Lie, ∀ v v', LieCorr (algebraMap R R') φ v v' ↔ v' = e (1 ⊗ₜ v) := by
  first | exact @GlobalTheory.RealMult.Obj.lieBaseChange_equiv | exact GlobalTheory.RealMult.Obj.lieBaseChange_equiv | (intros; apply GlobalTheory.RealMult.Obj.lieBaseChange_equiv <;> assumption)
end _root_.GlobalTheory.T
