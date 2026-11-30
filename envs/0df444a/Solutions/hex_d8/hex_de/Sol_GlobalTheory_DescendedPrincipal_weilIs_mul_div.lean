-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.weilIs_mul_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:14:15.244084+00:00
-- url     : https://prove2.me/submissions/9934fc22-24b0-47a6-87aa-ea6ecc46bd56

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_7b.hex_95.Thm_GlobalTheory_DescendedPrincipal_exists_theta_mul_div
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CommPairing_commIsOf_iff
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_1a.hex_dd.Thm_GlobalTheory_CommutatorPairing_commVal_indep
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_ee.hex_64.Thm_GlobalTheory_CommutatorPairing_gm_unitRes
import Theorems.hex_64.hex_6c.Thm_GlobalTheory_WeilIsogeny_weilIs_of_local
import Theorems.hex_93.hex_48.Thm_P2M_GlobalTheory_CommutatorPairing_overLE___bed2ac08eb35
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {N N' : LB A.left} (hN : N.IsLB) (hN' : N'.IsLB)
    {k : ℤ} {T : Over S} {x y : T ⟶ A} {c d : Γ(T.left, ⊤)ˣ} (h : WeilIs A N' k x y c)
    (h' : WeilIs A (LB.div N N') k x y d) : WeilIs A N k x y (c * d) := by
  have hQ : (LB.div N N').IsLB := LB.isLB_div hN hN'
  refine WeilIsogeny.weilIs_of_local hG hA hN fun p => ?_
  obtain ⟨V, hV, ⟨θx, θy, ex, ey⟩, H⟩ := h p
  obtain ⟨V', hV', ⟨ηx, ηy, fx, fy⟩, H'⟩ := h' p
  let t := overLE (inf_le_left : V ⊓ V' ≤ V)
  let t' := overLE (inf_le_right : V ⊓ V' ≤ V')
  obtain ⟨θx', ex'⟩ := exists_pull hN' θx t
  obtain ⟨θy', ey'⟩ := exists_pull hN' θy t
  obtain ⟨ηx', fx'⟩ := exists_pull hQ ηx t'
  obtain ⟨ηy', fy'⟩ := exists_pull hQ ηy t'
  have a₁ : θx'.pt = overResι (V ⊓ V') ≫ x := by rw [ex', ex, ← Category.assoc, overLE_ι]
  have a₂ : θy'.pt = overResι (V ⊓ V') ≫ y := by rw [ey', ey, ← Category.assoc, overLE_ι]
  have a₃ : ηx'.pt = overResι (V ⊓ V') ≫ x := by rw [fx', fx, ← Category.assoc, overLE_ι]
  have a₄ : ηy'.pt = overResι (V ⊓ V') ≫ y := by rw [fy', fy, ← Category.assoc, overLE_ι]
  obtain ⟨ξx, gx, vx⟩ := exists_theta_mul_div hN hN' _ θx' ηx' a₁ a₃
  obtain ⟨ξy, gy, vy⟩ := exists_theta_mul_div hN hN' _ θy' ηy' a₂ a₄
  refine ⟨V ⊓ V', ⟨hV, hV'⟩, ξx, ξy, gx, gy, (commIsOf_iff hN _ _ _).2 fun Z τ a z J hJ => ?_⟩
  choose J' hJ' using fun χ : Z.left ⟶ A.left => exists_chart hN' (χ z)
  have hJQ : Good (LB.div N N') z (fun χ => (J χ, J' χ)) := fun χ => ⟨hJ χ, hJ' χ⟩
  have b₁ := (commVal_indep hG hA hN' θx' θy' θx θy τ (τ ≫ t) (by rw [ex', Category.assoc])
    (by rw [ey', Category.assoc]) a z J' hJ').trans
    ((commIsOf_iff hN' _ _ _).1 (H θx θy ex ey) Z (τ ≫ t) a z J' hJ')
  have b₂ := (commVal_indep hG hA hQ ηx' ηy' ηx ηy τ (τ ≫ t') (by rw [fx', Category.assoc])
    (by rw [fy', Category.assoc]) a z _ hJQ).trans
    ((commIsOf_iff hQ _ _ _).1 (H' ηx ηy fx fy) Z (τ ≫ t') a z _ hJQ)
  have c₁ : (τ ≫ t).left ≫ V.ι = τ.left ≫ (V ⊓ V').ι :=
    congrArg (fun q => q.left) (show (τ ≫ t) ≫ overResι V = τ ≫ overResι (V ⊓ V') by rw [Category.assoc, overLE_ι])
  have c₂ : (τ ≫ t').left ≫ V'.ι = τ.left ≫ (V ⊓ V').ι :=
    congrArg (fun q => q.left) (show (τ ≫ t') ≫ overResι V' = τ ≫ overResι (V ⊓ V') by rw [Category.assoc, overLE_ι])
  have d₁ := b₁.trans ((gm_unitRes V c (τ ≫ t).left z).trans (congrArg (fun q => gm q z ⊤ c) c₁))
  have d₂ := b₂.trans ((gm_unitRes V' d (τ ≫ t').left z).trans (congrArg (fun q => gm q z ⊤ d) c₂))
  refine Eq.trans ?_ ((gm_unitRes (V ⊓ V') (c * d) τ.left z).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) d₁ d₂).symm)).symm
  unfold commVal
  rw [vx _ _ _ _ _ _ hJ hJ', vx _ _ _ _ _ _ hJ hJ', vy _ _ _ _ _ _ hJ hJ',
    vy _ _ _ _ _ _ hJ hJ', gx, gy, a₁, a₂, a₃, a₄]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.DescendedPrincipal
