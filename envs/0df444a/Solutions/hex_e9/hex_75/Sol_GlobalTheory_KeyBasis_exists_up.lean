-- Prove2me | solution 1 for GlobalTheory.KeyBasis.exists_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:28:37.644833+00:00
-- url     : https://prove2.me/submissions/36812bc4-e0df-4b8b-8473-292b13f4661f

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Theorems.hex_c7.hex_98.Thm_GlobalTheory_KeyBasis_mem_wc
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_14.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secOfIso_spec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyBasis
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw (pw isLB_pw)
open GlobalTheory.SectionLimit
variable {X Y Z : Scheme.{0}} {L : LB X} {M : LB Y} {C : Type} [CommRing C] {n N : ℕ}
namespace GlobalTheory.KeyBasis
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) {φ : Y ⟶ X} {w : LB.Iso M (L.pull φ)} (hw : w.IsGen)
    (a : LB.Sec (pw M (n : ℤ))) : ∃ s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => (n : ℤ))),
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : L.ι) (i : M.ι), φ (r z) ∈ L.U j → r z ∈ M.U i →
      gs r z (LB.wchart L (fun _ : Fin 1 => φ) (fun _ => j)) (s.f fun _ => j) =
        (gw w r z j i ^ n).val * gs r z (M.U i) (a.f i) := by
  have le : ∀ (i : M.ι) (j : Fin 1 → L.ι), M.U i ⊓ LB.wchart L (fun _ : Fin 1 => φ) j ≤
      (L.pull φ).U (fun _ => j 0) ⊓ M.U i := fun i j y hy => ⟨mem_pull.2 (Set.mem_iInter.1 hy.2 0), hy.1⟩
  let u : LB.Iso (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => (n : ℤ))) (pw M (n : ℤ)) :=
    ⟨fun p => (res (le p.1 p.2) (w.s (fun _ => p.2 0, p.1)) ^ n)⁻¹⟩
  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : M.ι) (j : Fin 1 → L.ι),
      r z ∈ M.U i ⊓ LB.wchart L (fun _ : Fin 1 => φ) j →
      gm r z (M.U i ⊓ LB.wchart L (fun _ : Fin 1 => φ) j) (u.s (i, j)) = (gw w r z (j 0) i ^ n)⁻¹ :=
    fun Z r z i j h => (map_inv _ _).trans (congrArg (·⁻¹) ((map_pow _ _ _).trans
      (congrArg (· ^ n) (gm_res r z (le i j) h _))))
  have hu : u.IsGen := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    refine unit_ext fun y hy => ?_
    refine ((gm_res (𝟙 Y) y _ hy _).trans (hv _ _ y i j hy.1)).trans (Eq.symm ?_)
    refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) ((gm_div _ _ (𝟙 Y) y (i, j) (i', j') hy).trans
      (congrArg₂ (fun s t => s * t⁻¹) (map_zpow _ (M.g i i') _) (gm_linComb L _ _ (𝟙 Y) y j j' hy.1.2 hy.2.2)))
      ((gm_res (𝟙 Y) y _ hy _).trans (hv _ _ y i' j' hy.2))).trans ?_)
    rw [(isGen_iff w).1 hw Y (𝟙 Y) y (j 0) (j' 0) i i' (Set.mem_iInter.1 hy.1.2 0) (Set.mem_iInter.1 hy.2.2 0)
      hy.1.1 hy.2.1, Fin.prod_univ_one]
    simp only [zpow_natCast, mul_pow, mul_inv, inv_pow, inv_inv]
    exact congrArg (· * _) (mul_comm _ _)
  have hA := DVR.linComb_isLB L hL (fun _ : Fin 1 => φ) (fun _ => (n : ℤ))
  have hB := isLB_pw hM (n : ℤ)
  refine ⟨DVR.secOfIso a hu hA hB, fun Z r z j i hj hi => ?_⟩
  have hm : r z ∈ LB.wchart L (fun _ : Fin 1 => φ) (fun _ => j) ⊓ M.U i := ⟨mem_wc hj, hi⟩
  refine (gs_res r z inf_le_left hm _).symm.trans ((congrArg (gs r z _)
    (DVR.secOfIso_spec a hu hA hB (fun _ => j) i)).trans ((gs_mul r z _ hm _ _).trans
      (congrArg₂ (· * ·) ?_ (gs_res r z _ hm _))))
  refine (gs_unit r z _ hm _).trans (congrArg Units.val ((map_inv _ _).trans ?_))
  exact (congrArg (·⁻¹) ((gm_res r z _ hm _).trans (hv Z r z i (fun _ => j) ⟨hi, mem_wc hj⟩))).trans (inv_inv _)
end GlobalTheory.KeyBasis
