-- Prove2me | solution 1 for PositivityTheory.ThKG.StdDict.vacuum_image_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:15:29.666674+00:00
-- url     : https://prove2.me/submissions/ecff9f4a-5c48-423d-a4c6-bea8c4141043

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_52.hex_fd.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_VacuumImageIntertwiner
import Theorems.hex_4c.hex_9d.Thm_PositivityTheory_ThKG_StdDict_lat_idem
import Theorems.hex_a9.hex_3f.Thm_PositivityTheory_ThKG_StdDict_map_smul_ring
import Theorems.hex_af.hex_17.Thm_PositivityTheory_ThKG_StdDict_lat_to
import Theorems.hex_d5.hex_f1.Thm_PositivityTheory_ThKG_StdDict_lat_from
import Theorems.hex_29.hex_06.Thm_PositivityTheory_ThKG_StdDict_hTens_zero
import Theorems.hex_cd.hex_a9.Thm_PositivityTheory_ThKG_StdDict_vac_ind
import Theorems.hex_d5.hex_b5.Thm_PositivityTheory_ThKG_StdDict_cancel_lr
import Theorems.hex_5e.hex_90.Thm_PositivityTheory_ThKG_StdDict_cancel_rl
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_30.hex_1d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_sub
import Theorems.hex_3d.hex_4f.Thm_GlobalTheory_LatVac_latAtV_at_stable
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_7a.hex_d4.Thm_PositivityTheory_KCo_IsSec_atM
import Theorems.hex_8a.hex_b3.Thm_PositivityTheory_KCo_IsSec_extM
import Theorems.hex_2b.hex_01.Thm_PositivityTheory_KCo_IsSec_fstM
import Theorems.hex_d7.hex_10.Thm_PositivityTheory_KCo_IsSec_sndM
import Theorems.hex_37.hex_e7.Thm_PositivityTheory_KCo_section_statement
import Theorems.hex_cf.hex_12.Thm_PositivityTheory_Member_ZakTransform_sub_mem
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
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.StdDict
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK PositivityTheory.ThK.SplitDict
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
  {ψ : AddChar (AF F) ℂ}
variable {b : GL (Fin n) (Fv F v)} {c : GL (Fin d) (Fv F v)}
namespace PositivityTheory.ThKG.StdDict
theorem _root_.solution {B : Base F E} (hB : B.IsGood σ) {r s r' s' : ℕ} (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') {φ}
    (hφ : M.IsVac B.ψ v φ) (hb : IsSplitBasis t X.L b) (hc : IsSplitBasis t W.L c) {ι} (hι : M.IsLinW B.ψ t b c ι) :
    ∃ c : ℂ, c ≠ 0 ∧ ι φ = c • intInd v := by
  obtain ⟨⟨sec, h⟩, -⟩ := section_statement F E σ hB.cm v t
  obtain ⟨e, e1, e2, e3⟩ := lat_idem hB.cm X W t
  refine vac_ind hB hX hW hφ hι (fun u u' hu h0 => hTens_zero h hu h0) (fun γ hγ => ⟨γ - e • γ, sub_mem hγ (e3 γ hγ), ?_, ?_⟩)
    (fun Y => ⟨secM sec (b.1 * Y * c.1ᵀ) 0, h.atM _ _, h.sndM _ _, ?_⟩) fun x hx h0 _ => ⟨lat_to h hb hc, fun H => ?_⟩
  · rw [Matrix.map_sub _ (map_sub _), map_smul_ring, e1, one_smul, sub_self]
  · rw [sub_sub_cancel, map_smul_ring, e2, zero_smul]
  · rw [h.fstM, cancel_lr]
  · obtain ⟨γ, hγ, h1, h2⟩ := lat_from hB.cm h hb hc H
    rw [cancel_rl] at h1
    rwa [h.extM (hx.kd_sub ((GlobalTheory.LatVac.latAtV_at_stable X W v).1 γ hγ)) h1.symm (h0.trans h2.symm)]
end PositivityTheory.ThKG.StdDict
