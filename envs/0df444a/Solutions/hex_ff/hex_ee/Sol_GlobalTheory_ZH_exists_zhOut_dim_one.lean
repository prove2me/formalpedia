-- Prove2me | solution 1 for GlobalTheory.ZH.exists_zhOut_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:44:39.566609+00:00
-- url     : https://prove2.me/submissions/03670ba3-7487-48de-8b62-6b13fba254a5

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_f2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationExistenceAndTorsionStatementsStatement
import Definitions.hex_12.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ZarhinGeometricOfSemistableReductionStatement
import Definitions.hex_b4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGeometricTestOfHasUniformisedTestStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPointStatement
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTuple
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModel
import Definitions.hex_c4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMem
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_bf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOverClosureOfIsFractionRing
import Theorems.hex_d1.hex_47.Thm_GlobalTheory_RealInhabitant_exists_real_dim_one_isFractionRing
import Theorems.hex_60.hex_f0.Thm_GlobalTheory_T_hasGeometricTest_of_hasUniformisedTest
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_T_thetaSystem_hasTests_of_real_point
import Theorems.hex_98.hex_c4.Thm_GlobalTheory_T_uniformisationExistence_and_torsion_statements
import Theorems.hex_4f.hex_90.Thm_GlobalTheory_T_zarhinGeometric_of_semistableReduction
import Theorems.hex_b5.hex_2b.Thm_GlobalTheory_ZH_DualSection_ff_div_th_mul_dotProduct_mem
import Theorems.hex_4f.hex_c6.Thm_GlobalTheory_ZH_FF_TT_ne_zero
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_ZH_GlobalGen_exists_global_generators
import Theorems.hex_2c.hex_c1.Thm_GlobalTheory_ZH_ThetaSys_mem_supI_iff_and_HH_eq_ker
import Theorems.hex_16.hex_ed.Thm_GlobalTheory_ZH_classical_points_and_local_regularity
import Theorems.hex_db.hex_6c.Thm_GlobalTheory_ZH_exists_admissible_affine_model_dividing_tuple
import Theorems.hex_eb.hex_cd.Thm_GlobalTheory_ZH_exists_at_test_of_cen
import Theorems.hex_c1.hex_93.Thm_GlobalTheory_ZH_exists_isEE_of_adm
import Theorems.hex_f5.hex_93.Thm_GlobalTheory_ZH_finite_over_closure_of_isFractionRing
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_ZH_isoFree_TT_and_supI_specializes
import Theorems.hex_27.hex_18.Thm_GlobalTheory_ZH_test_weights
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_01.hex_b9.Thm_GlobalTheory_norm_val_FF_eq_of_div
import Theorems.hex_1d.hex_5a.Thm_GlobalTheory_thetaSys_norm_FF_le_exp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.ZH
theorem solution : GlobalTheory.Published.SemistableReductionSt → ∃ (o Ω : Type) (_ : CommRing o) (_ : Field Ω) (_ : Algebra o Ω) (_ : ArithBase o Ω) (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.g = 1 ∧ S.Big ∧ S.HasTests ∧ ρ.HasU ∧ ρ.HasGeo ∧ S.admitted M U₀ ∧ S.IsEE M U₀ EE ∧ (∃ (n a : ℕ) (GG : Fin n → S.J → Ω), ∀ z : M.Z, ∀ x₀ ∈ S.supI M z, ∀ w : S.J → Ω, w ∈ Submodule.span (M.O z) (Set.range fun k j => GG k j / S.th x₀ ^ a) ↔ ∀ v ∈ EE.E z, w ⬝ᵥ v ∈ M.O z) ∧ Nonempty (ZHOut ρ M U₀ EE) ∧ ∃ (p : ℕ) (_ : Fact p.Prime) (y₀ : S.R →+* PadicAlgCl p), ∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1 := by
  intro hN
  have hLL : GlobalTheory.UT.LL := GlobalTheory.firstFiveLaws
  obtain ⟨hU, hTo⟩ := GlobalTheory.T.uniformisationExistence_and_torsion_statements
  obtain ⟨o, Ω, _, _, _, hb, S, ρ, hg, hB, hfr⟩ := GlobalTheory.RealInhabitant.exists_real_dim_one_isFractionRing hLL.1 hLL.2.1
  have := hb.ft
  have := hb.char
  have := hb.ded
  obtain ⟨hT, hU'⟩ := GlobalTheory.T.thetaSystem_hasTests_of_real_point hN hU hLL.1 hLL.2.1 hTo o Ω S ρ
  have hasU : ρ.HasU := fun p _ y₀ hy Fs => hU' p y₀ Fs hy
  have hGeo : ρ.HasGeo := GlobalTheory.T.hasGeometricTest_of_hasUniformisedTest hLL hTo o Ω S ρ hB hasU
  obtain ⟨M, U₀, hA, -, -⟩ := GlobalTheory.ZH.exists_admissible_affine_model_dividing_tuple o Ω S Unit (fun _ => 1) ⟨(), one_ne_zero⟩
    (finite_over_closure_of_isFractionRing o Ω _)
  have hO : S.Over₀ M U₀ := hA.1
  have hll := @GlobalTheory.ZH.classical_points_and_local_regularity o Ω _ _ _ _ _ M U₀ hO.normal
  have hte := @GlobalTheory.ZH.exists_at_test_of_cen o Ω _ _ _ _ S M U₀ hT hO
  have hwt := @GlobalTheory.ZH.test_weights o Ω _ _ _ _ S
  have h0a := @GlobalTheory.ZH.ThetaSys.mem_supI_iff_and_HH_eq_ker o Ω _ _ _ _ S M U₀ hO
  have h0b := @GlobalTheory.ZH.isoFree_TT_and_supI_specializes o Ω _ _ _ _ S M U₀ hO hll hte h0a
  have h11 := @GlobalTheory.thetaSys_norm_FF_le_exp o Ω _ _ _ _ S hwt
  have h12 := @GlobalTheory.norm_val_FF_eq_of_div o Ω _ _ _ _ S M U₀ hO h0a h11 hte
  have hne := @GlobalTheory.ZH.FF_TT_ne_zero o Ω _ _ _ _ S M U₀ hO hll hte h0a h0b hwt
  obtain ⟨EE, hE, hE₁⟩ := GlobalTheory.ZH.exists_isEE_of_adm o Ω S M U₀ hT hA
  have hsec := @GlobalTheory.ZH.DualSection.ff_div_th_mul_dotProduct_mem o Ω _ _ _ _ S M U₀ EE hA hll hte h0a h0b hwt h11 h12
    hne hE₁
  obtain ⟨n, a, GG, hGG⟩ := @GlobalTheory.ZH.GlobalGen.exists_global_generators o Ω _ _ _ _ S M U₀ EE hA hll.2 h0b hne hE₁ hsec
  have hgen : ∃ (n a : ℕ) (GG : Fin n → S.J → Ω), ∀ z : M.Z, ∀ x₀ ∈ S.supI M z, ∀ w : S.J → Ω,
      w ∈ Submodule.span (M.O z) (Set.range fun k j => GG k j / S.th x₀ ^ a) ↔ ∀ v ∈ EE.E z, w ⬝ᵥ v ∈ M.O z :=
    ⟨n, a, fun k j => GG k j, hGG⟩
  obtain ⟨ξ, -⟩ := hO.ne
  obtain ⟨x, -, hx, -⟩ := h0b.2.2.2 ξ ⊤ trivial
  obtain ⟨p, hp, y, hy⟩ := (hll.1 U₀ le_rfl hO.ne x hx).1
  obtain ⟨y₀, -, hy₀, -⟩ := hte x p y hy
  exact ⟨o, Ω, _, _, _, hb, S, ρ, M, U₀, EE, hg, hB, hT, hasU, hGeo, hA, hE, hgen,
    GlobalTheory.T.zarhinGeometric_of_semistableReduction hN o Ω S ρ hB M U₀ EE hO hE hgen, p, hp, y₀, hy₀⟩
