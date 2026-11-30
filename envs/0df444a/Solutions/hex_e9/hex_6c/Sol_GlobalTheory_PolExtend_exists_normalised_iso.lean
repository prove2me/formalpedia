-- Prove2me | solution 1 for GlobalTheory.PolExtend.exists_normalised_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:53:46.14916+00:00
-- url     : https://prove2.me/submissions/b4a6dba2-2484-4f0d-b3d1-7933ee22793a

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_05.hex_59.Thm_GlobalTheory_GenericExtend_gm_res_pullU
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace
namespace GlobalTheory.PolExtend
theorem _root_.solution {X X' Q U : Scheme.{0}} {L : LB X} {L' : LB X'} {g : Q ⟶ X} {J : Q ⟶ X'}
    (v : LB.Iso (L'.pull J) (L.pull g)) (hv : v.IsGen) {π : Q ⟶ U} {eU : U ⟶ Q} (hπ : eU ≫ π = 𝟙 U)
    {j₀ : L.ι} {j₀' : L'.ι} (h₀ : ∀ t, g (eU t) ∈ L.U j₀) (h₀' : ∀ t, J (eU t) ∈ L'.U j₀') :
    ∃ v' : LB.Iso (L'.pull J) (L.pull g), v'.IsGen ∧
      ∀ (T : Scheme.{0}) (κ : T ⟶ U) (z : T), gw v' (κ ≫ eU) z j₀ (fun _ => j₀') = 1 := by
  have hle : (⊤ : U.Opens) ≤ eU ⁻¹ᵁ ((L.pull g).U (fun _ => j₀) ⊓ (L'.pull J).U (fun _ => j₀')) :=
    fun t _ => ⟨mem_pull.2 (h₀ t), mem_pull.2 (h₀' t)⟩
  let c : Γ(U, ⊤)ˣ := res hle (pullU eU _ (v.s (fun _ => j₀, fun _ => j₀')))
  have ht : ∀ A : Q.Opens, A ≤ π ⁻¹ᵁ ⊤ := fun _ _ _ => trivial
  let v' : LB.Iso (L'.pull J) (L.pull g) := ⟨fun p => v.s p * (res (ht _) (pullU π ⊤ c))⁻¹⟩
  have hv' : ∀ (T : Scheme.{0}) (r : T ⟶ Q) (z : T) (j : L.ι) (k : (L'.pull J).ι), g (r z) ∈ L.U j →
      r z ∈ (L'.pull J).U k → gw v' r z j k = gw v r z j k * (gm (r ≫ π) z ⊤ c)⁻¹ := fun T r z j k hj hk => by
    have hm : r z ∈ (L.pull g).U (fun _ => j) ⊓ (L'.pull J).U k := ⟨mem_pull.2 hj, hk⟩
    refine (map_mul _ _ _).trans (congrArg (_ * ·) ((map_inv _ _).trans (congrArg (·⁻¹) ?_)))
    exact gm_res_pullU r π z (ht _) hm c
  refine ⟨v', (isGen_iff v').2 fun T r z j j' k k' hj hj' hk hk' => ?_, fun T κ z => ?_⟩
  · rw [hv' T r z j k hj hk, hv' T r z j' k' hj' hk', (isGen_iff v).1 hv T r z j j' k k' hj hj' hk hk',
      _root_.mul_assoc]
  · rw [hv' T _ z j₀ _ (h₀ (κ z)) (mem_pull.2 (h₀' (κ z))), Category.assoc, hπ, Category.comp_id,
      gm_res_pullU κ eU z hle trivial]
    exact mul_inv_cancel _
end GlobalTheory.PolExtend
