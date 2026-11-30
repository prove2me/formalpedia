-- Prove2me | solution 1 for GlobalTheory.PullLinear.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:21.308803+00:00
-- url     : https://prove2.me/submissions/a7e3215b-49bb-4180-a0e5-4e8227cdaea9

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Theorems.hex_bc.hex_bb.Thm_GlobalTheory_PullLinear_im_torus
import Theorems.hex_ed.hex_ec.Thm_GlobalTheory_PullLinear_exists_torus_of_im
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a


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
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R}
  {I' : Ideal R'} {D : DegPre R} {D' : DegPre R'} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I' D' e G') {F : D'.P.A.left ⟶ D.P.A.left}
  {h : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left}
namespace GlobalTheory.PullLinear
theorem _root_.solution {x' : D'.X} {x : D.X} (hp : g'.pG.left ≫ F = h ≫ g.pG.left)
    (hψ : ∀ κ : Fin 4, D'.Oφ g'.pG x' κ ≫ F = h ≫ D.Oφ g.pG x κ)
    {Z' : Over (Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1))))} (τ' : Z' ⟶ WeightPf.Te D' I' e) :
    ∃ (s : Z'.left ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (τ : Over.mk s ⟶ WeightPf.Te D I e),
      (τ ≫ g.i).left = (τ' ≫ g'.i).left ≫ h := by
  let y : Over.mk (((τ' ≫ g'.i).left ≫ h) ≫ (thickObj R I e G).hom) ⟶ thickObj R I e G :=
    Over.homMk ((τ' ≫ g'.i).left ≫ h) rfl
  have h1 : (τ' ≫ g'.i).left ≫ g'.pG.left = (τ' ≫ g'.i).left ≫ D'.Oφ g'.pG x' 3 := by
    refine (congrArg (·.left) (im_torus g' τ')).trans ?_
    exact (WeightPf.Oφ_comp ((Over.map (thick R' I' e)).map (τ' ≫ g'.i)) g'.pG x' 3).symm
  have h2 : im g y = 1 := by
    refine Over.OverMorphism.ext ?_
    refine Eq.trans ?_ (WeightPf.Oφ_comp ((Over.map (thick R I e)).map y) g.pG x 3)
    change ((τ' ≫ g'.i).left ≫ h) ≫ g.pG.left = ((τ' ≫ g'.i).left ≫ h) ≫ D.Oφ g.pG x 3
    rw [Category.assoc, Category.assoc, ← hp, ← hψ, ← Category.assoc, h1, Category.assoc]
  obtain ⟨τ, hτ⟩ := exists_torus_of_im g y h2
  exact ⟨_, τ, congrArg (·.left) hτ⟩
end GlobalTheory.PullLinear
