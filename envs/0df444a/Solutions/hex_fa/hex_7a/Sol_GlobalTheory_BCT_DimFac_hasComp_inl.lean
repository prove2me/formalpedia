-- Prove2me | solution 1 for GlobalTheory.BCT.DimFac.hasComp_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:16.073877+00:00
-- url     : https://prove2.me/submissions/5e215f3d-7f2e-45a6-ac4f-ad26071c7615

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompOfSurjective
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAllStatement
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProd
import Theorems.hex_6f.hex_a5.Thm_GlobalTheory_BCT_DimFac_ua_ext
import Theorems.hex_aa.hex_a8.Thm_GlobalTheory_BCT_DimFac_mem_lev
import Theorems.hex_ef.hex_46.Thm_GlobalTheory_BCT_DimFac_cInf_inl
import Theorems.hex_e1.hex_40.Thm_GlobalTheory_BCT_DimFac_cLoc_inl
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2b.hex_d5.Thm_GlobalTheory_BCT_DimFac_hasComp_of_surjective
import Theorems.hex_3a.hex_19.Thm_GlobalTheory_BCT_DimFac_mem_fix
import Theorems.hex_c5.hex_5c.Thm_GlobalTheory_Branching_isIrreducible_smallRep_unitary
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_CNorm_mem_fix
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_CuspMult_isIrreducible_comp_mulEquiv
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_DefU_embRet_apply
import Theorems.hex_fe.hex_ac.Thm_GlobalTheory_EmbUnitary_exists_equiv_unitaryGroup
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.DimFac
open GlobalTheory.DefU GlobalTheory.DefU.LocRet GlobalTheory.BCT.GlobLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Set (Pl E)}
variable {K' : ∀ w : Pl E, Subgroup (UL n w)}
namespace GlobalTheory.BCT.DimFac
theorem _root_.solution (π : AutSub E n) (v : InfinitePlace E) (lam : DomWeight n) (h : HasWeightAt π.V v.embedding lam) :
    HasComp π.rep (proj n S (.inl v)) (lev S K') (Module.finrank ℂ (nablaSq ℂ n lam)) := by
  obtain ⟨-, f, hf0, hfm, hf⟩ := h
  obtain ⟨e, he⟩ := GlobalTheory.EmbUnitary.exists_equiv_unitaryGroup E n v.embedding
  let σ := (GlobalTheory.Branching.sqRep ℂ n lam).comp ((cEmb v.embedding).comp (embU n v.embedding).subtype)
  have heq : σ = (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam).comp e.toMulEquiv.toMonoidHom := by
    ext x : 1
    change GlobalTheory.Branching.sqRep ℂ n lam (cEmb v.embedding (x : UA E n)) =
      GlobalTheory.Branching.sqRep ℂ n lam (GlobalTheory.Branching.unitaryIncl n (e x))
    rw [he]
  have hσ : Representation.IsIrreducible σ := by
    rw [heq]
    exact GlobalTheory.CuspMult.isIrreducible_comp_mulEquiv _ e.toMulEquiv
      (GlobalTheory.Branching.isIrreducible_smallRep_unitary n lam)
  have htop : fixed σ ⊥ = ⊤ := Submodule.eq_top_iff'.2 fun x => mem_fix.2 fun g hg => by
    rw [Subgroup.mem_bot.1 hg, map_one, Module.End.one_apply]
  have := hasComp_of_surjective π.rep (proj n S (.inl v)) (lev S K') (embRet v.embedding)
    (fun x => ⟨x, embRet_apply _ x⟩) (fun g => embRet_apply _ (embRet v.embedding g)) σ hσ ⊥
    (by rw [htop]; exact top_ne_bot) (f.codRestrict π.V hfm)
    (fun h => hf0 (LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun h x)))
    (fun g x => Subtype.ext (hf (embRet v.embedding g) x)) ⊥
    (fun g hg => Subgroup.mem_bot.2 (Subtype.ext (ua_ext
      ((cInf_inl (S := S) v g).trans (by rw [(mem_lev.1 hg).1, map_one]; exact (map_one _).symm))
      fun u => (cLoc_inl (S := S) v g u).trans (map_one _).symm)))
    (fun k hk => ⟨1, one_mem _, by rw [Subgroup.mem_bot.1 hk, map_one]⟩)
  rwa [htop, finrank_top] at this
end GlobalTheory.BCT.DimFac
