-- Prove2me | solution 1 for GlobalTheory.ThetaDescent.moved_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:43:57.304925+00:00
-- url     : https://prove2.me/submissions/5800d559-7561-4fe0-b131-d4b8161be84f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ThetaDescent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar GlobalTheory.ThetaBaseChange
  GlobalTheory.FamFieldPull
variable {S S' W : Scheme.{0}} {g : S' ⟶ S} {t : W ⟶ S} {t' : W ⟶ S'}
variable {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {Φ : A'.left ⟶ A.left} {L : LB A.left} {L' : LB A'.left}
omit [GrpObj A] [GrpObj A']
namespace GlobalTheory.ThetaDescent
theorem _root_.solution {v : LB.Iso L' (L.pull Φ)} {ω : (Over.mk t ⊗ A).left ⟶ (Over.mk t' ⊗ A').left}
    {Ω : (Over.mk t' ⊗ A').left ⟶ (Over.mk t ⊗ A).left} (hΩ : Ω ≫ ω = 𝟙 _)
    (H₂ : Ω ≫ (snd (Over.mk t) A).left = (snd (Over.mk t') A').left ≫ Φ) {k : ℤ}
    {s' : LB.Sec (LPow A' L' k (Over.mk t'))} {s : LB.Sec (LPow A L k (Over.mk t))} (m : Moved v ω s' s)
    {Z : Scheme.{0}} (r : Z ⟶ (Over.mk t' ⊗ A').left) (z : Z) {J J'} (hJ : Good L z J) (hJ' : Good L' z J') :
    secVal s (r ≫ Ω) z J = (wGerm v z J J' (r ≫ (snd (Over.mk t') A').left) ^ k).val * secVal s' r z J' := by
  have e : (r ≫ Ω) ≫ ω = r := by rw [Category.assoc, hΩ, Category.comp_id]
  have e₂ : (r ≫ Ω) ≫ (snd (Over.mk t) A).left = (r ≫ (snd (Over.mk t') A').left) ≫ Φ := by
    rw [Category.assoc, H₂, Category.assoc]
  have c := m Z (r ≫ Ω) z _ _ (hJ ((r ≫ Ω) ≫ (snd (Over.mk t) A).left))
    (hJ' (((r ≫ Ω) ≫ ω) ≫ (snd (Over.mk t') A').left))
  rw [e] at c
  refine c.trans ?_
  rw [e₂]
  rfl
end GlobalTheory.ThetaDescent
