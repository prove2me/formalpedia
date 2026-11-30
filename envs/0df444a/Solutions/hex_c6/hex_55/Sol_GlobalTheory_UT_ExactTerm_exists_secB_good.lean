-- Prove2me | solution 1 for GlobalTheory.UT.ExactTerm.exists_secB_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:57:11.260257+00:00
-- url     : https://prove2.me/submissions/4a5793a0-4f47-4586-9c7d-18bdeceeedfa

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_UT_ExactTerm_exists_good_point
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_UT_ExactTerm_exists_generator_ne_zero
import Theorems.hex_05.hex_49.Thm_GlobalTheory_ThetaPtMove_ptSecT_snd
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_VVRank_exists_gen_pullTo
import Theorems.hex_0b.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_comp_cQ
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ExactTerm
open GlobalTheory.ThetaPtMove
namespace GlobalTheory.UT.ExactTerm
theorem _root_.solution (hL : Laws) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (D : DegPre R) (χ : D.X) : ∃ b : D.SecB 1 χ,
      (∀ σ : D.SecB 1 χ, ∃ c : R, ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (J), Good D.P.L z J →
          sval σ r z J = Geo.Tor.cst (r ≫ D.P.A.hom) z c * sval b r z J) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) (n : ℕ), 2 ≤ n →
        (n : K) ≠ 0 → ∀ a : Over.mk t ⟶ D.P.A, ∃ x : Over.mk t ⟶ D.P.A, x ^ n = 1 ∧
          ∀ z J, Good D.P.L z J → IsUnit (sval b (a * x).left z J) := by
  have hM := D.P.isLB
  obtain ⟨β, hβ, hβ'⟩ := exists_generator_ne_zero hL.secBaseChange D.P
  obtain ⟨ξ₀, hξ₀⟩ := exists_gen_of_local D.P.L hM (K := Fin 2)
    ![(D.c χ).left, (1 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ D.P.A).left] ![-1, 1]
  obtain ⟨ξ, hξ, vξ⟩ := VVRank.exists_gen_pullTo (φ' := ![(SectionScalarValuation.cQ D D.P.A χ).left, (1 : D.P.A ⟶ D.P.A).left]) ξ₀ hξ₀
    D.P.A.hom (fun i => by
      fin_cases i
      · rfl
      · exact congrArg (fun q : D.P.A ⟶ D.P.A => q.left) (MonObj.comp_one (M := D.P.A) (toUnit D.P.A)))
  let τ : D.P.A ⟶ D.P.A := 𝟙 _ * SectionScalarValuation.cQ D D.P.A χ
  let τ' : D.P.A ⟶ D.P.A := 𝟙 _ * (SectionScalarValuation.cQ D D.P.A χ)⁻¹
  have hτ : ∀ {T : Over (Spec (CommRingCat.of R))} (y : T ⟶ D.P.A), y ≫ τ = y * SectionScalarValuation.cQ D T χ := fun y => by
    rw [MonObj.comp_mul, Category.comp_id, SectionScalarValuation.comp_cQ]
  have hττ : τ ≫ τ' = 𝟙 _ := by
    rw [MonObj.comp_mul, Category.comp_id, GrpObj.comp_inv, SectionScalarValuation.comp_cQ, mul_inv_cancel_right]
  obtain ⟨b, hb⟩ := exists_sec hM (φ' := D.famφB χ) (ε' := DegPre.famε 1) (fun U _ h => by
    have p := SectionScalarValuation.prod_famB D (𝟙 D.P.A) χ 1 h
    simp only [Over.id_left, Category.id_comp] at p
    rw [p, Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_two]
    simp [τ, _root_.mul_assoc]) (pullMulSec β τ.left ξ hξ)
  have vb : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (J), Good D.P.L z J →
      sval b r z J = sval β (r ≫ τ.left) z J * (val ξ r z J).val := fun Z r z J hJ =>
    (hb Z r z J hJ).trans (sval_pullMulSec _ _ _ hξ r z hJ)
  refine ⟨b, fun σ => ?_, fun K _ _ t n hn hK a => ?_⟩
  · obtain ⟨s, hs⟩ := exists_sec hM (φ' := fun _ : Fin 1 => 𝟙 D.P.A.left) (ε' := fun _ => 1) (fun U _ h => by
      have p := SectionScalarValuation.prod_famB D τ' χ 1 h
      have e : τ' * SectionScalarValuation.cQ D D.P.A χ = 𝟙 _ := inv_mul_cancel_right _ _
      rw [e] at p
      rw [Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_two]
      refine (congrArg₂ (· * ·) p rfl).trans ?_
      simp [_root_.mul_assoc, mul_left_comm]) (pullMulSec σ τ'.left _ (invGen_isGen _ _ _ _ hξ))
    obtain ⟨c, hc⟩ := hβ s
    refine ⟨c, fun Z r z J hJ => ?_⟩
    have q := (hc Z (r ≫ τ.left) z J hJ).symm.trans ((hs Z _ z J hJ).trans (sval_pullMulSec _ _ _ _ _ z hJ))
    rw [val_inv, vξ _ _ z J hJ, Category.assoc, Category.assoc, ← Over.comp_left, hττ, Over.w τ, Over.id_left,
      Category.comp_id, ← vξ _ _ z J hJ] at q
    rw [vb Z r z J hJ, ← _root_.mul_assoc, q, Units.inv_mul_cancel_right]
  · obtain ⟨th, h₀, hth⟩ := hβ' K t
    obtain ⟨x, hx, hu⟩ := exists_good_point hL.goodPt hL.polBaseChange D.P t hn hK th h₀ (a * SectionScalarValuation.cQ D _ χ)
    refine ⟨x, hx, fun z J hJ => ?_⟩
    have q := hu z J hJ
    rw [hth _ _ z J hJ, ptSecT_snd, mul_right_comm, ← hτ, Over.comp_left] at q
    rw [vb _ _ z J hJ]
    exact q.mul (Units.isUnit _)
end GlobalTheory.UT.ExactTerm
