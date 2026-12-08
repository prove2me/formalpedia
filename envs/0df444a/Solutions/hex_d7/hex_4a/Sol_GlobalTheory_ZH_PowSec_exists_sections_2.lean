-- Prove2me | solution 2 for GlobalTheory.ZH.PowSec.exists_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:38:22.345555+00:00
-- url     : https://prove2.me/submissions/a0d350ab-e044-4511-ad90-28011eb36c88

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Definitions.hex_e4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisOriginValuesRegularAndUnit
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentOnFibresOfClosedPoints
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasis
import Theorems.hex_b1.hex_a0.Thm_GlobalTheory_ZH_PowSec_exists_pack
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_5e.hex_7c.Thm_GlobalTheory_GlueModels_exists_glue
import Theorems.hex_44.hex_da.Thm_GlobalTheory_GrpDense_exists_generic
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_HolHom_le_preimage_iff
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_NormGlue_exists_generic
import Theorems.hex_ce.hex_3e.Thm_GlobalTheory_NormGlue_valF_comp_appIso
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_cb.hex_b0.Thm_GlobalTheory_ZH_PowSec_exists_generic
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_ZH_PowSec_exists_glue
import Theorems.hex_9b.hex_8c.Thm_GlobalTheory_ZH_PowSec_exists_ne
import Theorems.hex_3e.hex_db.Thm_GlobalTheory_ZH_PowSec_le_wchart
import Theorems.hex_41.hex_ef.Thm_GlobalTheory_ZH_PowSec_val_junk
import Theorems.hex_b1.hex_93.Thm_GlobalTheory_ZH_PowSec_val_linComb_g
import Theorems.hex_4d.hex_e5.Thm_GlobalTheory_ZH_PowSec_val_unit_ne
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_df.hex_8c.Thm_GlobalTheory_ZH_ZHPre_exists_generic
import Theorems.hex_b3.hex_c2.Thm_GlobalTheory_ZH_ZHPre_hom_genericPoint
import Theorems.hex_cd.hex_25.Thm_GlobalTheory_ZH_basis_origin_values_regular_and_unit
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_ZH_eq_of_valF_generic
import Theorems.hex_8b.hex_50.Thm_P2M_GlobalTheory_ZH_PowSec_le_inf__76c67c379445
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {Q : ZHPre ρ M U₀}
namespace GlobalTheory.ZH.PowSec
theorem _root_.solution : GlobalTheory.Published.SemistableReductionSt → ThmUSt → Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (Q : ZHPre ρ M U₀), S.Over₀ M U₀ → S.IsEE M U₀ EE → Q.SecO EE → ∀ (W : M.Z.Opens) (x₀ : S.Gam) (b : Matrix S.J S.J Ω), (∀ z ∈ W, x₀ ∈ S.supI M z ∧ EE.E z = Submodule.span (M.O z) (Set.range b)) → ∃ σ : S.J → ∀ j, Γ(Q.G.left, Q.G.hom ⁻¹ᵁ W ⊓ (LB.LinComb Q.L.L (K := Fin 1) (fun _ => 𝟙 Q.G.left) (fun _ => (S.N : ℤ))).U j), (∀ i, σ i ∈ secOn (LB.LinComb Q.L.L (K := Fin 1) (fun _ => 𝟙 Q.G.left) (fun _ => (S.N : ℤ))) (Q.G.hom ⁻¹ᵁ W) ∧ GenVal ρ M U₀ Q.u₀ Q.G Q.φ Q.L.L Q.w S.N ρ.s (fun l => b i l / S.th x₀) _ (σ i)) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ M.Z), Set.range x ⊆ W → (∀ g : Sp K ⟶ Q.G.left, g ≫ Q.G.hom = x → ∃ i j, valF g _ (σ i j) ≠ 0) ∧ ∀ c : S.J → K, (∀ (g : Sp K ⟶ Q.G.left) (j : _), g ≫ Q.G.hom = x → ∑ i, c i * valF g _ (σ i j) = 0) → c = 0 := by
  intro h1 h2 h3 h4 h5 o Ω _ _ _ _ S ρ M U₀ EE Q hS hE hQ W x₀ b hb
  have hloc := fun (z : M.Z) (hz : z ∈ W) => (exists_isAffineOpen_mem_and_subset hz).imp
    fun W' (h : IsAffineOpen W' ∧ z ∈ W' ∧ (W' : Set M.Z) ⊆ W) => And.intro h (exists_pack hS hQ h.1 ⟨z, h.2.1⟩
      (hb z hz).1.1 (fun y hy => (hb y (h.2.2 hy)).2) fun y hy =>
        basis_origin_values_regular_and_unit h1 h2 h3 h4 h5 o Ω S ρ M U₀ EE hS hE y x₀ b (hb y (h.2.2 hy)).1
          (hb y (h.2.2 hy)).2)
  obtain ⟨F, _, β, g, r, jP, g2, -, -, hξ⟩ := Q.exists_generic hS.ne
  have hβ : (g ≫ Q.φ) ≫ Q.G.hom = spMap β ≫ M.pt := by
    rw [Category.assoc, Q.cart.1.w]; exact g2
  generalize g ≫ Q.φ = ξ at hξ hβ
  clear g2 g r jP
  have hid : ∀ {K : Type} [Field K] {g : Sp K ⟶ Q.G.left} {j : Fin 1 → Q.L.L.ι},
      ⊤ ≤ g ⁻¹ᵁ (Q.G.hom ⁻¹ᵁ W ⊓ LB.wchart Q.L.L (fun _ => 𝟙 Q.G.left) j) → ⊤ ≤ g ⁻¹ᵁ Q.L.L.U (j 0) :=
    fun h _ hz => Set.mem_iInter.1 (h hz).2 0
  choose σ hσ using fun (i : S.J) (j : Fin 1 → Q.L.L.ι) =>
    exists_glue (Q.G.hom ⁻¹ᵁ W ⊓ LB.wchart Q.L.L (fun _ => 𝟙 Q.G.left) j)
      (GV Q (fun l => b i l / S.th x₀) (j 0)) ξ hξ (fun h v v' H H' => H.unique hS.ne hβ (hid h) H')
      (fun y hy => by
        obtain ⟨W', ⟨-, hz, -⟩, O, τ, hO, -, hu, -⟩ := hloc _ hy.1
        let y' : (Q.G.hom ⁻¹ᵁ W').toScheme := ⟨y, hz⟩
        obtain ⟨k, hk⟩ := exists_chart hO y'
        obtain ⟨u, hu⟩ := hu (j 0) k
        have hy' : y' ∈ LB.wchart Q.L.L (fun _ : Fin 1 => (Q.G.hom ⁻¹ᵁ W').ι) (fun _ => j 0) ⊓ O.U k :=
          ⟨Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy.2 0, hk⟩
        refine ⟨_, ((Q.G.hom ⁻¹ᵁ W').ι.appIso _).inv.hom (u.val * resG _ inf_le_right ((τ i).f k)),
          ⟨y', hy', rfl⟩, fun K _ g q1 q2 => ?_⟩
        obtain ⟨h, rfl⟩ : ∃ h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W').toScheme, h ≫ (Q.G.hom ⁻¹ᵁ W').ι = g :=
          ⟨IsOpenImmersion.lift _ g (by
            rintro _ ⟨w, rfl⟩
            obtain ⟨v, -, hv⟩ := q1 (x := w) trivial
            exact ⟨v, hv⟩), IsOpenImmersion.lift_fac _ _ _⟩
        rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq] at q1
        rw [NormGlue.valF_comp_appIso]
        intro β' g' r' jP' k1 k2 k3 kj
        refine ((hu K β' h (by rw [← k1, Category.assoc, Q.cart.1.w]; exact k2) (hid q2)
          (le_preimage_mono h inf_le_right q1)).2 i β' g' r' jP' k1 k2 k3 kj).trans (congrArg (_ * ·) ?_)
        exact ((valR_mul h _ q1 _ _).trans (congrArg (_ * ·) (valR_res h _ q1 _))).symm)
  refine ⟨σ, fun i => ⟨fun j j' => eq_of_valF_generic ξ hξ fun h => ?_, ?_⟩, fun K _ _ x hx => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, j = fun _ => a := ⟨j 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    obtain ⟨a', rfl⟩ : ∃ a, j' = fun _ => a := ⟨j' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    have q1 := le_preimage_mono ξ inf_le_left h
    have q2 := le_inf' (le_preimage_mono ξ inf_le_left q1) (le_preimage_mono ξ inf_le_right h)
    refine (valR_res ξ _ h _).trans (Eq.trans ?_ ((valR_mul ξ _ h _ _).trans
      (congrArg₂ (· * ·) (valR_res ξ _ h _) (valR_res ξ _ h _))).symm)
    refine ((hσ i _ F ξ q1).unique hS.ne hβ (hid q1) ((hσ i _ F ξ q2).chart (hid q2) (hid q1))).trans
      (congrArg (· * _) ?_)
    exact (val_linComb_g (I := Fin 1) Q.L.L (𝟙 _) _ a a' ξ (hid q1) (hid q2)).symm
  · intro K _ β' g r jP jL k1 k2 k3 k4 k5
    exact hσ i (fun _ => jL) K _ (le_inf' ((top_le_preimage_iff _ _).2 k5)
      (le_wchart _ _ _ fun _ => (top_le_preimage_iff _ _).2 k4)) β' g r jP rfl k1 k2 ((top_le_preimage_iff _ _).2 k3)
  · obtain ⟨W', ⟨-, hz, hle⟩, O, τ, hO, hτ, hu, hind⟩ := hloc _ (hx ⟨IsLocalRing.closedPoint K, rfl⟩)
    have hx' : ⊤ ≤ x ⁻¹ᵁ W' := (le_preimage_iff x _).2 hz
    have hne : genericPoint Q.G.left ∈ Q.G.hom ⁻¹ᵁ W' := by
      change Q.G.hom _ ∈ W'
      rw [Q.hom_genericPoint]
      exact (genericPoint_specializes _).mem_open W'.isOpen hz
    have : Nonempty (Q.G.hom ⁻¹ᵁ W').toScheme := ⟨⟨_, hne⟩⟩
    have : IsIntegral (Q.G.hom ⁻¹ᵁ W').toScheme := isIntegral_of_isOpenImmersion (Q.G.hom ⁻¹ᵁ W').ι
    obtain ⟨ξ, rfl⟩ : ∃ h : Sp F ⟶ (Q.G.hom ⁻¹ᵁ W').toScheme, h ≫ (Q.G.hom ⁻¹ᵁ W').ι = ξ :=
      ⟨IsOpenImmersion.lift _ ξ (by
        rintro _ ⟨w, rfl⟩
        exact ⟨⟨_, hne⟩, (hξ w).symm⟩), IsOpenImmersion.lift_fac _ _ _⟩
    have hξ' : ∀ w, ξ w = genericPoint _ := fun w => (Q.G.hom ⁻¹ᵁ W').ι.isOpenEmbedding.injective
      ((hξ w).trans (genericPoint_eq_of_isOpenImmersion _).symm)
    have hrel : ∀ (a : Q.L.L.ι) (k : O.ι) (h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W').toScheme),
        ⊤ ≤ (h ≫ (Q.G.hom ⁻¹ᵁ W').ι) ⁻¹ᵁ Q.L.L.U a → ⊤ ≤ h ⁻¹ᵁ O.U k → ∃ v : K, v ≠ 0 ∧ ∀ i,
          valF (h ≫ (Q.G.hom ⁻¹ᵁ W').ι) _ (σ i fun _ => a) = v * valF h _ ((τ i).f k) := fun a k h q1 q2 => by
      obtain ⟨u, hu⟩ := hu a k
      have q := le_inf' (le_wchart Q.L.L _ (fun _ : Fin 1 => a) fun _ => q1) q2
      have hl : LB.wchart Q.L.L (fun _ : Fin 1 => (Q.G.hom ⁻¹ᵁ W').ι) (fun _ => a) ⊓ O.U k ≤ (Q.G.hom ⁻¹ᵁ W').ι ⁻¹ᵁ
          (Q.G.hom ⁻¹ᵁ W ⊓ LB.wchart Q.L.L (fun _ : Fin 1 => 𝟙 Q.G.left) fun _ => a) := fun y hy =>
        ⟨hle y.2, Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy.1 0⟩
      refine ⟨_, val_unit_ne h q u, fun i => ?_⟩
      have e : ((Q.G.hom ⁻¹ᵁ W').ι.appLE _ _ hl).hom (σ i fun _ => a) = u.val * resG _ inf_le_right ((τ i).f k) :=
        eq_of_valF_generic ξ hξ' fun q => by
          have q' := le_preimage_comp ξ _ hl q
          refine (valR_appLE ξ _ hl q _).trans (Eq.trans ?_
            ((valR_mul ξ _ q _ _).trans (congrArg (_ * ·) (valR_res ξ _ q _))).symm)
          exact (hσ i _ F _ q').unique hS.ne hβ (hid q')
            ((hu F β ξ hβ (hid q') (le_preimage_mono ξ inf_le_right q)).2 i)
      exact (valR_appLE h _ hl q _).symm.trans ((congrArg (valR h _) e).trans
        ((valR_mul h _ q _ _).trans (congrArg (_ * ·) (valR_res h _ q _))))
    refine ⟨fun g hg => ?_, fun c hc => hind K x ((top_le_preimage_iff _ _).1 hx') c fun g k hg => ?_⟩
    · subst hg
      obtain ⟨h, rfl⟩ : ∃ h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W').toScheme, h ≫ (Q.G.hom ⁻¹ᵁ W').ι = g :=
        ⟨IsOpenImmersion.lift _ g (by
          rintro _ ⟨w, rfl⟩
          exact ⟨⟨_, hx' (x := w) trivial⟩, rfl⟩), IsOpenImmersion.lift_fac _ _ _⟩
      obtain ⟨a, ha⟩ := exists_le_preimage_of_iSup_eq_top (h ≫ (Q.G.hom ⁻¹ᵁ W').ι) Q.L.isLB.cover
      obtain ⟨k, hk⟩ := exists_le_preimage_of_iSup_eq_top h hO.cover
      obtain ⟨v, hv, H⟩ := hrel a k h ha hk
      obtain ⟨i, hi⟩ := exists_ne hτ h hk
      exact ⟨i, fun _ => a, (H i).trans_ne (mul_ne_zero hv hi)⟩
    · by_cases hk : ⊤ ≤ g ⁻¹ᵁ O.U k
      · obtain ⟨a, ha⟩ := exists_le_preimage_of_iSup_eq_top (g ≫ (Q.G.hom ⁻¹ᵁ W').ι) Q.L.isLB.cover
        obtain ⟨v, hv, H⟩ := hrel a k g ha hk
        refine mul_left_cancel₀ hv ((Finset.mul_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          ((hc _ (fun _ => a) hg).trans (mul_zero v).symm)))
        exact (mul_left_comm _ _ _).trans (congrArg (c i * ·) (H i).symm)
      · exact Finset.sum_eq_zero fun i _ => by rw [val_junk g hk, mul_zero]
end GlobalTheory.ZH.PowSec
