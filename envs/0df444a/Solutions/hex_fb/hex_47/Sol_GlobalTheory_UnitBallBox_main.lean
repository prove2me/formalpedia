-- Prove2me | solution 1 for GlobalTheory.UnitBallBox.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:26:23.065531+00:00
-- url     : https://prove2.me/submissions/8ec9e484-9caa-4297-9f54-8f4f15850611

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsLeastOfDiscrete
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FamEqOnClassOfEq
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LinOfSval
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyMultilinearMapStatement
import Definitions.hex_4e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyPowerDegreeStatement
import Definitions.hex_ff.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamThrough
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Theorems.hex_e9.hex_7c.Thm_GlobalTheory_NuBox_le_val_prod
import Theorems.hex_16.hex_76.Thm_GlobalTheory_T_exists_boxFamily_multilinear_map
import Theorems.hex_87.hex_65.Thm_GlobalTheory_T_exists_box_family_power_degree
import Theorems.hex_7d.hex_15.Thm_GlobalTheory_UnitBallBox_box_secScal
import Theorems.hex_0b.hex_00.Thm_GlobalTheory_UnitBallBox_box_zero
import Theorems.hex_ad.hex_cd.Thm_GlobalTheory_UnitBallBox_eq_sum_of_classes
import Theorems.hex_26.hex_a7.Thm_GlobalTheory_UnitBallBox_exists_comp_off
import Theorems.hex_e7.hex_1c.Thm_GlobalTheory_UnitBallBox_exists_fam_through
import Theorems.hex_aa.hex_ad.Thm_GlobalTheory_UnitBallBox_lin_pull
import Theorems.hex_ac.hex_b5.Thm_GlobalTheory_UnitBallBox_sum_f
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_ValuedPrincipal_exists_val_eq
import Theorems.hex_ee.hex_2e.Thm_GlobalTheory_ValuedPrincipal_exists_val_eq_rat
import Theorems.hex_28.hex_40.Thm_GlobalTheory_exists_representatives_mod_nsmul
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_e3.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_constBF_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnitBallBox
set_option maxHeartbeats 800000
theorem solution : Laws → Laws2 → Laws4 → TwistBaseChangeStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] (ϖ : V), Irreducible ϖ → ∀ (j : ℕ) (D D' : DegData V (maximalIdeal V)) (pD : IsPowDeg D'.toPre D.toPre j) (Q : D.toPre.X → ℤ), QForm.IsQ D.toPre ϖ Q → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] [IsAlgClosed F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ k : ℕ, 1 ≤ k → ∀ S : Fam D'.toPre F k, NuGe D' (fun x => ∑ i, Q (pD.xe x i)) F v k S 0 → ∃ (l : ℕ) (c : Fin l → F) (s : Fin l → Fin j → Fam D.toPre F k) (S' : Fin l → Fam D'.toPre F k), (∀ a, (0 : WithTop ℚ) ≤ v (c a)) ∧ (∀ a i, NuGe D Q F v k (s a i) 0) ∧ (∀ a, IsBoxFam pD F k (S' a) (s a)) ∧ S = ∑ a, c a • S' a := by
  intro hL hL₂ hL₄ hT V _ _ _ _ ϖ hϖ j D D' pD Q hQ F _ _ _ v hv k hk S hS
  classical
  have hG := hL.globalFns
  obtain ⟨bx, hbx⟩ := GlobalTheory.T.exists_boxFamily_multilinear_map hG V j D.toPre D'.toPre pD F k
  obtain ⟨-, e, he⟩ := exists_representatives_mod_nsmul D'.toPre.X k hk
  have hπ : v (algebraMap (FractionRing V) F (algebraMap V (FractionRing V) ϖ)) = ((1 : ℚ) : WithTop ℚ) := by
    have h1 : HasVal ϖ (algebraMap V (FractionRing V) ϖ) 1 := ⟨1, by simp⟩
    rw [hv _ _ h1]; simp
  choose t ht₀ ht using fun α : D.toPre.X => ValuedPrincipal.exists_val_eq_rat v hπ ((Q α : ℚ) / k)
  have hinv : ∀ α, ((-((Q α : ℚ) / k) : ℚ) : WithTop ℚ) ≤ v (t α)⁻¹ := fun α => by
    obtain ⟨r, hr, hr'⟩ := ValuedPrincipal.exists_val_eq v (ht₀ α)
    rw [ht, WithTop.coe_inj] at hr
    rw [hr', hr]
  choose g hg hg₀ hgν using fun α σ => exists_fam_through hG hϖ D hQ F hv hk α σ
  choose n a σ σF hσ ha hsum using fun x => hS (e x)
  choose l c f f' hf hlin using fun x m => GlobalTheory.T.exists_box_family_power_degree hL hL₂ hL₄ hT V j D.toPre D'.toPre pD k hk (e x) (σ x m)
  let N := Σ x, Σ m : Fin (n x), Fin (l x m)
  let G : N → Fin j → Fam D.toPre F k := fun p i => g (pD.xe (e p.1) i) (f p.1 p.2.1 p.2.2 i (pD.xe (e p.1) i))
  let b : N → F := fun p =>
    a p.1 p.2.1 * algebraMap (FractionRing V) F (algebraMap V (FractionRing V) (c p.1 p.2.1 p.2.2))
  let E := (Fintype.equivFin N).symm
  have hB : ∀ p, IsBoxFam pD F k (bx (G p)) (G p) := fun p => (hbx _ _).2 rfl
  refine ⟨_, fun u => b (E u) * ∏ i, (t (pD.xe (e (E u).1) i))⁻¹,
    fun u i => t (pD.xe (e (E u).1) i) • G (E u) i, fun u => bx fun i => t (pD.xe (e (E u).1) i) • G (E u) i,
    fun u => ?_, fun u i => hgν _ _ _ (ht _).ge, fun u => (hbx _ _).2 rfl, ?_⟩
  · beta_reduce
    generalize E u = p
    obtain ⟨x, m, u⟩ := p
    have h₁ := ha x m
    have h₂ := GC.v_alg_nonneg hϖ hv (c x m u)
    have h₃ := NuBox.le_val_prod v Finset.univ _ _ fun i => hinv (pD.xe (e x) i)
    rw [AddValuation.map_mul, AddValuation.map_mul]
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h₁ h₂) h₃)
    rw [add_zero, ← WithTop.coe_add, Finset.sum_neg_distrib, ← Finset.sum_div]
    push_cast
    simp
  · have hE : ∑ u, (b (E u) * ∏ i, (t (pD.xe (e (E u).1) i))⁻¹) •
        (bx fun i => t (pD.xe (e (E u).1) i) • G (E u) i) = ∑ p, b p • bx (G p) := by
      rw [← E.sum_comp]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [bx.map_smul_univ, smul_smul, _root_.mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht₀ _), _root_.mul_one]
    rw [hE, Fintype.sum_sigma]
    refine eq_sum_of_classes hG e he S _ (fun x jj => ?_) (fun x β hβ jj => ?_)
    · rw [hsum x jj, Fintype.sum_sigma, sum_f]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [lin_pull (c x m) (σ x m) (fun u => f' x m u (e x)) (hlin x m) (σF x m)
        (fun u => (bx (G ⟨x, m, u⟩)).s (e x)) (hσ x m)
        (fun u => box_secScal pD (hB ⟨x, m, u⟩) (hf x m u) (e x) fun i => hg _ _) jj, sum_f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [smul_f, b, constBF_eq, resTop, map_mul, _root_.mul_assoc]
    · obtain ⟨i, hi⟩ := exists_comp_off pD k hβ
      rw [sum_f]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [smul_f, box_zero pD (hB ⟨x, p⟩) β i (hg₀ _ _ _ hi) jj, mul_zero]
