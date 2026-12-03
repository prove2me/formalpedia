-- Prove2me | solution 1 for GlobalTheory.PsiCoordLocal.exists_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:54:53.774601+00:00
-- url     : https://prove2.me/submissions/083fd13f-37ae-4b60-93ae-7ef7ca27b95f

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
variable (D : DegPre R) (χ : D.X)
namespace GlobalTheory.PsiCoordLocal
theorem _root_.solution (j j' : PUnit → D.P.L.ι) {V : (Spec (CommRingCat.of R)).Opens}
    (hj : V ≤ (D.c χ).left ⁻¹ᵁ D.P.L.U (j PUnit.unit)) (hj' : V ≤ (D.c χ).left ⁻¹ᵁ D.P.L.U (j' PUnit.unit))
    (h : jK R ⁻¹ᵁ V ≤ (LB.LinComb D.P.L (K := PUnit) (fun _ => D.xK χ) (fun _ => -1)).U j)
    (h' : jK R ⁻¹ᵁ V ≤ (LB.LinComb D.P.L (K := PUnit) (fun _ => D.xK χ) (fun _ => -1)).U j') :
    ∃ u : Γ(Spec (CommRingCat.of R), V)ˣ, res h ((D.psi χ).s j) = pullU (jK R) V u * res h' ((D.psi χ).s j') := by
  have l : V ≤ (D.c χ).left ⁻¹ᵁ (D.P.L.U (j PUnit.unit) ⊓ D.P.L.U (j' PUnit.unit)) := fun y hy => ⟨hj hy, hj' hy⟩
  refine ⟨(res l (pullU (D.c χ).left _ (D.P.L.g (j PUnit.unit) (j' PUnit.unit)))) ^ (-1 : ℤ), unit_ext fun y hy => ?_⟩
  have hy' : jK R y ∈ V := hy
  have t := gen_trans (D.psi_gen χ) (𝟙 (TK R).left) y (j := j) (j' := j') (h hy) (h' hy)
  refine (gm_res _ y h hy _).trans (t.trans (Eq.trans ?_ (map_mul _ _ _).symm))
  refine congrArg₂ (· * ·) (Eq.symm ?_) (gm_res _ y h' hy _).symm
  refine (gm_pull (𝟙 _) (jK R) y V hy' _).trans ?_
  rw [Category.id_comp]
  refine (map_zpow _ _ _).trans (Eq.trans ?_ (Fintype.prod_unique _).symm)
  refine congrArg (· ^ (-1 : ℤ)) ((gm_res (jK R) y l hy' _).trans ?_)
  refine (gm_pull (jK R) (D.c χ).left y _ (l hy') _).trans ?_
  rw [Category.id_comp]; rfl
end GlobalTheory.PsiCoordLocal
