-- Prove2me | solution 1 for GlobalTheory.Algebraise.exists_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:51:15.838186+00:00
-- url     : https://prove2.me/submissions/c2822990-6567-4fa6-98c1-e08dad44b322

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
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_2a.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull__6a8fb3a1b1a4
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
variable {X X' Y Y₂ Z : Scheme.{0}} {L : LB X} {L' : LB X'}
namespace GlobalTheory.Algebraise
theorem _root_.solution (g : Y ⟶ X) (g' : Y ⟶ X') (v : LB.Iso (L'.pull g') (L.pull g)) (hv : v.IsGen) (ψ : Y₂ ⟶ Y)
    (g₂ : Y₂ ⟶ X) (g₂' : Y₂ ⟶ X') (e : ψ ≫ g = g₂) (e' : ψ ≫ g' = g₂') :
    ∃ u : LB.Iso (L.pull g₂) (L'.pull g₂'), u.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (z : Z) (j : L.ι) (j' : L'.ι), g₂ (r z) ∈ L.U j → g₂' (r z) ∈ L'.U j' →
        gw u r z j' (fun _ => j) = (gw v (r ≫ ψ) z j (fun _ => j'))⁻¹ := by
  subst e e'
  have le : ∀ (J : PUnit → L.ι) (J' : PUnit → L'.ι), (L'.pull (ψ ≫ g')).U J' ⊓ (L.pull (ψ ≫ g)).U J ≤
      ψ ⁻¹ᵁ ((L.pull g).U J ⊓ (L'.pull g').U J') := fun J J' y hy =>
    ⟨mem_pull.2 (mem_pull₂.1 hy.2), mem_pull.2 (mem_pull₂.1 hy.1)⟩
  let u : LB.Iso (L.pull (ψ ≫ g)) (L'.pull (ψ ≫ g')) :=
    ⟨fun p => (res (le p.2 p.1) (pullU ψ _ (v.s (p.2, p.1))))⁻¹⟩
  have hu : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (z : Z) (j : L.ι) (j' : L'.ι), (ψ ≫ g) (r z) ∈ L.U j →
      (ψ ≫ g') (r z) ∈ L'.U j' → gw u r z j' (fun _ => j) = (gw v (r ≫ ψ) z j (fun _ => j'))⁻¹ := by
    intro Z r z j j' hj hj'
    have hm : r z ∈ (L'.pull (ψ ≫ g')).U (fun _ => j') ⊓ (L.pull (ψ ≫ g)).U (fun _ => j) :=
      ⟨mem_pull.2 hj', mem_pull.2 hj⟩
    exact (map_inv _ _).trans (congrArg (·⁻¹) ((gm_res r z (le _ _) hm _).trans (gm_pull r ψ z _ (le _ _ hm) _)))
  refine ⟨u, (isGen_iff u).2 fun Z r z j j' k k' hj hj' hk hk' => ?_, hu⟩
  have hk₀ := mem_pull.1 hk
  have hk₀' := mem_pull.1 hk'
  have h₁ := hu Z r z (k PUnit.unit) j hk₀ hj
  have h₂ := hu Z r z (k' PUnit.unit) j' hk₀' hj'
  have h₃ := (isGen_iff v).1 hv Z (r ≫ ψ) z (k PUnit.unit) (k' PUnit.unit) (fun _ => j) (fun _ => j') hk₀ hk₀'
    (mem_pull.2 hj) (mem_pull.2 hj')
  have h₄ := gm_pull_g (ψ ≫ g) r z hk₀ hk₀'
  rw [gm_pull_g g' (r ≫ ψ) z hj hj', Category.assoc, Category.assoc] at h₃
  refine h₁.trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg (fun t => _ * t⁻¹) h₄) h₂).symm)
  rw [h₃, mul_inv, mul_inv, inv_inv, mul_comm (_⁻¹) (gm (r ≫ ψ ≫ g') z _ _)]
end GlobalTheory.Algebraise
