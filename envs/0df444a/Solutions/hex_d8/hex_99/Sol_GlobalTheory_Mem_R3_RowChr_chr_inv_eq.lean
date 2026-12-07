-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowChr.chr_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:50:36.80954+00:00
-- url     : https://prove2.me/submissions/33eaec9b-7bd4-419e-a399-7e472811c3de

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_4d.hex_11.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IdTransSM
import Definitions.hex_eb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacter
import Theorems.hex_e5.hex_83.Thm_GlobalTheory_Mem_R3_RowChr_lamKJ_inv
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_Mem_R3_RowChr_lamQ_inv
import Theorems.hex_41.hex_d7.Thm_GlobalTheory_Mem_R3_RowChr_prod_uSG
import Theorems.hex_cd.hex_95.Thm_GlobalTheory_Mem_R3_RowChr_lam_congr
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_80.hex_1e.Thm_Formalism_L2_Col_prod_uSG
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowChr
namespace GlobalTheory.Mem.R3.RowChr
theorem _root_.solution {X : Formalism.L2.Col.Fields} {Pr : Formalism.L2.Col.Primes X} {R : Ranks} (Ch : Formalism.L2.Col.Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
    (hd : ∀ P ∈ Formalism.L2.Col.QE sel (mu : Formalism.L2.DIV.Chr X.F X.E X.K), P ∉ Pr.vGs)
    {a : ℕ} (e : a = R.N R.m - 1) (M : ∀ P : Pl X.E, GL (Fin a) (kP P)) (g : Formalism.L2.Col.G0 X.E Pr.vGs R.r)
    (z : Formalism.L2.Col.GLG X.E (R.N R.m - 1) (Formalism.L2.Col.rowSG Pr sel mu))
    (hz : ∀ w, z w = Units.map (Matrix.reindexAlgEquiv (kP w.1) (kP w.1) (finCongr e)).toMonoidHom (M w.1))
    (hu : z⁻¹ * Formalism.L2.Col.unipotentGroupBlockEmbedding Pr sel mu (Formalism.L2.Col.r_le_X' R) g ∈ ((Formalism.L2.Col.rowTyKK Ch sel mu).inv).grp)
    (σ : X.Kˣ →* ℂˣ) (χ : ℕ → ∀ P : Pl X.E, (kP P)ˣ →* ℂˣ) (ξ : ∀ P : Pl X.E, (kP P)ˣ →* ℂˣ)
    (hχ : ∀ w (hw : w ∈ Pr.vGs) (s : Fin R.m) c, σ (Ch.chi s ⟨w, hw⟩ c) = χ ((s : ℕ) + 1) w c)
    (hξ : ∀ P ∈ Formalism.L2.Col.QE sel (mu : Formalism.L2.DIV.Chr X.F X.E X.K), ∀ c,
      σ (resChar (mu : Formalism.L2.DIV.Chr X.F X.E X.K) P c) = ξ P c) :
    σ ((Formalism.L2.Col.rowTyKK Ch sel mu).inv.chr ⟨_, hu⟩) =
      (∏ PP ∈ Pr.vGs, ∏ c ∈ Finset.range R.m, χ (c + 1) PP (dBlk (blkOf R.r R.t) (c + 1) (M PP))) *
        ∏ PP ∈ Formalism.L2.Col.QE sel (mu : Formalism.L2.DIV.Chr X.F X.E X.K), (ξ PP (dBlk (blk2 R.r) 1 (M PP)))⁻¹ := by
  have hn := Formalism.L2.Col.rank_X'_eq R
  rw [Formalism.L2.Col.LevFam.chr_apply, map_prod]
  refine prod_uSG hd _ _ _ (fun w hw => ?_) (fun w hw hw' => ?_)
  · have e' := Formalism.L2.Col.LevFam.glue_of_mem (Formalism.L2.Col.rowTyK (R := R) Ch)
      (Formalism.L2.Col.rowTyQ R (mu : Formalism.L2.DIV.Chr X.F X.E X.K) _) w hw
    refine (congrArg σ ((lam_congr e' _ _).trans (lamKJ_inv e hn (Formalism.L2.Col.r_le_X' R) _
      (M w.1) (g ⟨w.1, hw⟩) _ ?_ _))).trans ?_
    · show (z w)⁻¹ * Formalism.L2.Col.extGLG _ _ w = _
      rw [Formalism.L2.Col.extGLG_of_mem _ w hw, hz w]
      rfl
    · rw [map_prod]
      refine Finset.prod_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.1 hs
      rw [Formalism.L2.Col.chiAt, Formalism.L2.Col.extChi, dif_pos hs']
      exact hχ w.1 hw ⟨s, hs'⟩ _
  · have e' := Formalism.L2.Col.LevFam.glue_of_not (Formalism.L2.Col.rowTyK (R := R) Ch)
      (Formalism.L2.Col.rowTyQ R (mu : Formalism.L2.DIV.Chr X.F X.E X.K) _) w hw
    refine (congrArg σ ((lam_congr e' _ _).trans (lamQ_inv e hn _ (M w.1) _ ?_ _))).trans ?_
    · show (z w)⁻¹ * Formalism.L2.Col.extGLG _ _ w = _
      rw [Formalism.L2.Col.extGLG_of_not _ w hw, hz w]
    · rw [map_inv, hξ w.1 hw']
end GlobalTheory.Mem.R3.RowChr
