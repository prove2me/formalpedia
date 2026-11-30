-- Prove2me | solution 1 for GlobalTheory.Algebraise.exists_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:49:43.106502+00:00
-- url     : https://prove2.me/submissions/ed1c729f-41d9-4e6a-840c-b43558bbc824

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquivStatement
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_Algebraise_gm_pull_g
import Theorems.hex_c0.hex_c9.Thm_GlobalTheory_Algebraise_mem_wc
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_77.hex_72.Thm_GlobalTheory_SectionRingIso_vl_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
variable {X X' Y Y₂ Z : Scheme.{0}} {L : LB X} {L' : LB X'}
namespace GlobalTheory.Algebraise
theorem _root_.solution (g : Y ⟶ X) {n : ℕ} (s : H0 (L.pull g) n) :
    ∃ s' : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => g) (fun _ => (n : ℤ))),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : L.ι), g (r z) ∈ L.U j →
        gs r z (LB.wchart L (fun _ : Fin 1 => g) (fun _ => j)) (s'.f fun _ => j) = vl s r z (fun _ _ => j) := by
  have le : ∀ j : Fin 1 → L.ι, LB.wchart L (fun _ : Fin 1 => g) j ≤ ch (L.pull g) (fun _ _ => j 0) :=
    fun j y hy => mem_ch.2 (mem_pull.2 (mem_wc.1 hy))
  refine ⟨LBGerm.secOfGerm (M := LB.LinComb L (K := Fin 1) (fun _ => g) (fun _ => (n : ℤ)))
    (fun j => (Y.presheaf.map (homOfLE (le j)).op).hom (s.f fun _ _ => j 0)) fun y j j' hj hj' => ?_,
    fun Z r z j hj => gs_res r z (le _) (mem_wc.2 hj) _⟩
  refine (gs_res (𝟙 Y) y (le j) hj _).trans ((vl_trans s (𝟙 Y) y (j := fun _ _ => j 0) (j' := fun _ _ => j' 0)
    (mem_pull.2 (mem_wc.1 hj)) (mem_pull.2 (mem_wc.1 hj'))).trans
    (congrArg₂ (· * ·) ?_ (gs_res (𝟙 Y) y (le j') hj' _).symm))
  refine Eq.trans ?_ (congrArg Units.val
    (gm_linComb L (fun _ : Fin 1 => g) (fun _ => (n : ℤ)) (𝟙 Y) y j j' hj hj')).symm
  rw [Fin.prod_univ_one, zpow_natCast, Units.val_pow_eq_pow_val]
  exact congrArg (fun u : (Y.presheaf.stalk y)ˣ => u.val ^ n) (gm_pull_g g (𝟙 Y) y (mem_wc.1 hj) (mem_wc.1 hj'))
end GlobalTheory.Algebraise
