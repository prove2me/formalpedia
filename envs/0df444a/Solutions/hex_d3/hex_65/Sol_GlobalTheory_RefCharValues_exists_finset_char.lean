-- Prove2me | solution 1 for GlobalTheory.RefCharValues.exists_finset_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:11:31.269369+00:00
-- url     : https://prove2.me/submissions/7e83dd68-c5ff-4314-9b4d-b60ddbfcfef3

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetOfKer
import Theorems.hex_80.hex_f8.Thm_GlobalTheory_RefCharValues_exists_finset_of_ker
import Theorems.hex_b9.hex_f9.Thm_GlobalTheory_RefCharValues_exists_finset_emb
import Theorems.hex_98.hex_1f.Thm_GlobalTheory_RefCharValues_exists_class
import Theorems.hex_d2.hex_8d.Thm_GlobalTheory_RefCharValues_sign_zpow_even
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_a5.Thm_GlobalTheory_CharFin_char_finUnit_finite_order
import Theorems.hex_00.hex_49.Thm_GlobalTheory_HeckeInfExp_eq_inf
import Theorems.hex_c5.hex_45.Thm_GlobalTheory_IdeleParts_congr_open_and_parts
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_UnitarySplit_parts_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RefCharValues
namespace GlobalTheory.RefCharValues
theorem _root_.solution (D : D7) (c : (AE D)ˣ →* Circle) (χ : Formalism.L2.Host.HChar D.host.E) (hc : ChrEq c χ)
    {I : Type} [Fintype I] (φ : I → D.host.E →+* ℂ) (k : I → ℤ) (hi : χ.HasInf φ fun i => 2 * k i) :
    ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ ∀ F : Subfield ℂ, (∀ z ∈ S, z ∈ F) →
      ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → ((c x : Circle) : ℂ) ∈ F := by
  classical
  obtain ⟨-, a, b, -, -, hab, ha, hb⟩ := GlobalTheory.IdeleParts.congr_open_and_parts D
  obtain ⟨N, -, -, m, hm, hm1⟩ := GlobalTheory.CharFin.char_finUnit_finite_order D c hc.1.1
  obtain ⟨cl, hcl⟩ := exists_class D
  obtain ⟨S₁, hS₁, hE⟩ := exists_finset_emb D.host.E
  obtain ⟨S, hS, h⟩ := exists_finset_of_ker (Circle.coeHom.comp (c.comp b)) cl
    (S₁ ∪ Polynomial.nthRootsFinset m (1 : ℂ))
    (fun z hz => by
      rcases Finset.mem_union.1 hz with h | h
      · exact hS₁ z h
      · refine IsAlgebraic.of_pow hm ?_
        rw [(Polynomial.mem_nthRootsFinset hm _).1 h]
        exact isAlgebraic_one)
    (fun F hF x hx => by
      obtain ⟨e, he1, he2⟩ := hcl x hx
      have hF1 := hE F fun z hz => hF z (Finset.mem_union_left _ hz)
      let y : (AE D)ˣ := Units.map (incA D).toMonoidHom e
      have hu : FinUnit (b (x * y⁻¹)) := ⟨(hb _).1, by rw [(hb _).2]; exact he1, by rw [← map_inv, (hb _).2]; exact he2⟩
      have h1 : ((c (b (x * y⁻¹)) : Circle) : ℂ) ∈ F :=
        hF _ (Finset.mem_union_right _ ((Polynomial.mem_nthRootsFinset hm _).2 (by
          rw [← Circle.coe_pow, hm1 _ hu, Circle.coe_one])))
      have h2 : ((c (a y) : Circle) : ℂ) ∈ F := by
        rw [GlobalTheory.HeckeInfExp.eq_inf D c χ hc e _ _ (hab _) (hb _).1 (hb _).2, hi e]
        refine prod_mem fun i _ => ?_
        rw [sign_zpow_even _ ((map_ne_zero _).2 e.ne_zero)]
        exact zpow_mem (div_mem (hF1 _ _) (hF1 ((starRingEnd ℂ).comp (φ i)) _)) _
      have h3 : c (a y) * c (b y) = 1 := by rw [← map_mul, ← hab y]; exact hc.1.2 e
      have h4 : c (b x) = c (b (x * y⁻¹)) * (c (a y))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h3, ← map_mul, ← map_mul, inv_mul_cancel_right]
      show ((c (b x) : Circle) : ℂ) ∈ F
      rw [h4, Circle.coe_mul, Circle.coe_inv]
      exact mul_mem h1 (inv_mem h2))
  refine ⟨S, hS, fun F hF x hx => ?_⟩
  have h1 : b x = x := Units.ext (GlobalTheory.PlaceIdem.parts_inj D _ _ ((hb x).1.trans hx.symm) (hb x).2)
  have h2 : ((c (b x) : Circle) : ℂ) ∈ F := h F hF x
  rwa [h1] at h2
end GlobalTheory.RefCharValues
