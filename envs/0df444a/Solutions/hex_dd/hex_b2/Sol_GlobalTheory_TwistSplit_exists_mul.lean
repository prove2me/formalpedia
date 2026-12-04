-- Prove2me | solution 1 for GlobalTheory.TwistSplit.exists_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:36.784193+00:00
-- url     : https://prove2.me/submissions/bbc69d0d-245d-4ce2-9510-77c1fb5fa342

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
import Theorems.hex_87.hex_c2.Thm_GlobalTheory_TwistSplit_qv_compat
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d1.hex_df.Thm_GlobalTheory_exists_sec_of_refinement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {M N : LB X} {q : Y ⟶ X}
namespace GlobalTheory.TwistSplit
theorem _root_.solution (hM : M.IsLB) (hN : N.IsLB) (u : ∀ l, Γ(Y, q ⁻¹ᵁ N.U l)ˣ)
    (hu : ∀ (y : Y) l l', q y ∈ N.U l → q y ∈ N.U l' → gm (𝟙 Y) y (q ⁻¹ᵁ N.U l) (u l) =
      gm (𝟙 Y ≫ q) y (N.U l ⊓ N.U l') (N.g l l') * gm (𝟙 Y) y (q ⁻¹ᵁ N.U l') (u l')) (s : (LB.div M N).Sec) :
    ∃ v : (M.pull q).Sec, ∀ (r : Y ⟶ Y) (y : Y) (i : M.ι) (l : N.ι), q (r y) ∈ M.U i → q (r y) ∈ N.U l →
      pv v r y i = qv s (r ≫ q) y i l * (gm r y (q ⁻¹ᵁ N.U l) (u l)).val := by
  have hM' := Semi.LB.isLB_pull hM q
  have le : ∀ a : M.ι × N.ι, q ⁻¹ᵁ (M.U a.1 ⊓ N.U a.2) ≤ q ⁻¹ᵁ N.U a.2 := fun a y hy => hy.2
  obtain ⟨t, val⟩ : ∃ t : ∀ a : M.ι × N.ι, Γ(Y, q ⁻¹ᵁ (M.U a.1 ⊓ N.U a.2)), ∀ (r : Y ⟶ Y) (y : Y) (a : M.ι × N.ι),
      q (r y) ∈ M.U a.1 ⊓ N.U a.2 → gs r y _ (t a) =
        qv s (r ≫ q) y a.1 a.2 * (gm r y (q ⁻¹ᵁ N.U a.2) (u a.2)).val :=
    ⟨fun a => (q.app (M.U a.1 ⊓ N.U a.2)).hom (s.f a) * resG Y (le a) (u a.2).val, fun r y a hy =>
      (gs_mul r y _ hy _ _).trans (congrArg₂ (· * ·) (gs_pull r q y _ hy _)
        ((gs_res r y _ hy _).trans (gs_unit r y _ (le a hy) _)))⟩
  obtain ⟨v, hv⟩ := exists_sec_of_refinement hM' (fun a : M.ι × N.ι => q ⁻¹ᵁ (M.U a.1 ⊓ N.U a.2))
    (fun a _ => a.1) (fun _ _ hy => mem_pull.2 hy.1)
    (fun y => (exists_chart hM (q y)).elim fun k hk => (exists_chart hN (q y)).elim fun l hl => ⟨(k, l), hk, hl⟩) t
    (fun y a b ha hb => by
      refine (val (𝟙 Y) y a ha).trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg Units.val
        (gm_pull_g (𝟙 Y) y (fun _ => a.1) (fun _ => b.1) (mem_pull.2 ha.1) (mem_pull.2 hb.1)))
          (val (𝟙 Y) y b hb)).symm)
      rw [qv_compat s (𝟙 Y ≫ q) y ha hb, hu y a.2 b.2 ha.2 hb.2, Units.val_mul, Units.val_mul,
        _root_.mul_mul_mul_comm, _root_.mul_assoc (Units.val _), Units.inv_mul, _root_.mul_one])
  refine ⟨v, fun r y i l hi hl => ?_⟩
  have e := hv (r y) (fun _ => i) (i, l) (mem_pull.2 hi) ⟨hi, hl⟩
  have c := gm_self hM' (𝟙 Y) (r y) (i := fun _ => i) (mem_pull.2 hi)
  replace e := e.trans ((congrArg (fun w : (Y.presheaf.stalk (r y))ˣ => w.val * _) c).trans (_root_.one_mul _))
  exact (gs_stalkMap r y _ (mem_pull.2 hi) _).trans ((congrArg _ e).trans
    ((gs_stalkMap r y _ (show r y ∈ q ⁻¹ᵁ (M.U i ⊓ N.U l) from ⟨hi, hl⟩) _).symm.trans (val r y (i, l) ⟨hi, hl⟩)))
end GlobalTheory.TwistSplit
