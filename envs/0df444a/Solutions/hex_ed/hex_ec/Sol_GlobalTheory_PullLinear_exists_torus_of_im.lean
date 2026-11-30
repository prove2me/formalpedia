-- Prove2me | solution 1 for GlobalTheory.PullLinear.exists_torus_of_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:56:52.606202+00:00
-- url     : https://prove2.me/submissions/c33db9cc-eb89-475f-9bcc-38051bce6864

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Theorems.hex_e6.hex_a0.Thm_GlobalTheory_PullLinear_ext_of_pullback
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_TorusCoord_exists_torus
import Theorems.hex_28.hex_88.Thm_GlobalTheory_TorusCoord_im_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullLinear
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.PullLinear
theorem _root_.solution {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    (y : Z ⟶ thickObj R I e G) (h : im g y = 1) : ∃ τ : Z ⟶ WeightPf.Te D I e, τ ≫ g.i = y := by
  have h1 : y ≫ g.q = (1 : Z ⟶ thickObj R I e G) ≫ g.q := by
    refine ext_of_pullback _ ?_
    have := congrArg (·.left) (h.trans (im_one g).symm)
    exact ((Category.assoc _ _ _).trans this).trans (Category.assoc _ _ _).symm
  obtain ⟨τ, hτ⟩ := exists_torus g y 1 h1
  exact ⟨τ, by rw [hτ, _root_.mul_one]⟩
end GlobalTheory.PullLinear
