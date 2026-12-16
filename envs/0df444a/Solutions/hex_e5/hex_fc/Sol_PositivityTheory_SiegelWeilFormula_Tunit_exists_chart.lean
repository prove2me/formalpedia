-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Tunit.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:47.850176+00:00
-- url     : https://prove2.me/submissions/99663248-4248-409a-9025-da34e9dcc9f9

import Definitions.hex_91.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_THeis
import Definitions.hex_01.hex_6e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_JjMulJj
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinateChangeRealisedWithDoubleStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_90.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_TChart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_10.hex_4b.Thm_GlobalTheory_AdelicSvN_act_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_RatAut_act_mul
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_RatWeilOp_act_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_ef.hex_4e.Thm_P2M_PositivityTheory_SiegelWeilFormula_TBij_act_one__da1e423ab571
import Theorems.hex_bd.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_I2_act_one__0e1c20d5757a
import Theorems.hex_b4.hex_a1.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_card_ix
import Theorems.hex_49.hex_f8.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_coordinates_rational
import Theorems.hex_47.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_eq
import Theorems.hex_0d.hex_df.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_symplecticForm_coordinates
import Theorems.hex_df.hex_fd.Thm_PositivityTheory_SiegelWeilFormula_TBij_exists_symp
import Theorems.hex_24.hex_02.Thm_PositivityTheory_SiegelWeilFormula_TBij_jj_mul_jj
import Theorems.hex_18.hex_a1.Thm_PositivityTheory_SiegelWeilFormula_TBij_rat_surj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.RatWeilOp
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tunit
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory.SiegelWeilFormula.TBij PositivityTheory.SiegelWeilFormula.TBij.Adp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Tunit
theorem _root_.solution (d : SD σ) : ∃ (τ : d.κ ≃ Ix d)
    (d' : Darboux (symp (R := AF F) (cA σ) (-1) (incM F d.A.J) (dbl (incM F d.Y.J))) d.κ),
    GlobalTheory.TowU.IsRat d' ∧ ∀ w, d'.e w = c0 d τ w := by
  classical
  have hD := d.ok.dbl
  let τ : d.κ ≃ Ix d := Fintype.equivOfCardEq (card_ix d)
  obtain ⟨a, ha, hact⟩ := exists_symp d.dd.e (c0 d τ) (fun w w' => by rw [symplecticForm_coordinates, sy_eq]) (by
    rintro w ⟨y, z, h⟩
    obtain ⟨x, hx⟩ := rat_surj d.bs d.dd.e (fun x => hD.rat x) y z
    obtain rfl : w = incM F x := d.dd.e.injective (h.trans hx.symm)
    exact coordinates_rational d τ x)
  set J := jj d.κ F with hJ
  set b := -(J * aᵀ * J) with hb
  have hba : b * a = 1 := by
    rw [hb, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc aᵀ, ha, jj_mul_jj, neg_neg]
  have hab : a * b = 1 := mul_eq_one_comm.1 hba
  have hinv : ∀ w, act (b.map (algebraMap F (AF F))) (c0 d τ w) = d.dd.e w := fun w => by
    rw [hact w, ← act_mul, ← Matrix.map_mul, hba, Matrix.map_one _ (map_zero _) (map_one _), act_one']
  have hright : ∀ u, c0 d τ (d.dd.e.symm (act (b.map (algebraMap F (AF F))) u)) = u := fun u => by
    rw [hact, LinearEquiv.apply_symm_apply, ← act_mul, ← Matrix.map_mul, hab,
      Matrix.map_one _ (map_zero _) (map_one _), act_one']
  let e' : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E) ≃ₗ[AF F] (d.κ → AF F) × (d.κ → AF F) :=
    { c0 d τ with
      invFun := fun u => d.dd.e.symm (act (b.map (algebraMap F (AF F))) u)
      left_inv := fun w => by
        show d.dd.e.symm (act (b.map (algebraMap F (AF F))) (c0 d τ w)) = w
        rw [hinv, LinearEquiv.symm_apply_apply]
      right_inv := hright }
  refine ⟨τ, ⟨e', fun w w' => ?_⟩, fun x => ?_, fun w => rfl⟩
  · rw [d.dd.form]
    show om (d.dd.e w) (d.dd.e w') = om (c0 d τ w) (c0 d τ w')
    rw [symplecticForm_coordinates, sy_eq]
  · obtain ⟨y, z, h⟩ := coordinates_rational d τ x
    exact ⟨y, z, h⟩
end PositivityTheory.SiegelWeilFormula.Tunit
