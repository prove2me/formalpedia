-- Prove2me | solution 1 for GlobalTheory.GeneratorLaw.Rep.family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:16:49.252848+00:00
-- url     : https://prove2.me/submissions/348aeb72-71fb-41b7-a310-bbc2e1321b98

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_0d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GeneratorSchemeProperties
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGrpObjSplitExtensionOfGenerators
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_GeneratorLaw_compat_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GeneratorLaw
variable {X Y Y' : Scheme.{0}} {L : LB X}
namespace GlobalTheory.GeneratorLaw
namespace Rep
theorem _root_.solution {b : Y ⟶ X} {s : ∀ i : L.ι, Γ(Y, b ⁻¹ᵁ L.U i)ˣ} (hs : GenScheme.Compat L b s) :
    Rep L (fun _ _ k => (k b)⁻¹) (fun _ r z J => gm r z (b ⁻¹ᵁ L.U (J (r ≫ b))) (s _)) := by
  refine ⟨PUnit, inferInstance, fun _ => b, fun _ => -1,
    ⟨fun j => res (LB.wchart_le L (fun _ : PUnit => b) j PUnit.unit) (s (j PUnit.unit))⟩, fun i j => ?_,
    fun V _ k => by simp, fun Z r z J hJ => gm_res r z _ (hJ.mem (fun _ : PUnit => b) r) _⟩
  refine unit_ext fun y hy => ?_
  refine ((gm_res _ y _ hy _).trans (gm_res _ y _ hy.1 _)).trans (Eq.trans ?_ ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (gm_linComb L _ _ (𝟙 Y) y i j hy.1 hy.2)
      ((gm_res _ y _ hy _).trans (gm_res _ y _ hy.2 _)))).symm)
  rw [(compat_iff s).1 hs _ (𝟙 Y) y (i PUnit.unit) (j PUnit.unit) (Set.mem_iInter.1 hy.1 PUnit.unit)
    (Set.mem_iInter.1 hy.2 PUnit.unit)]
  simp
end Rep
end GlobalTheory.GeneratorLaw
