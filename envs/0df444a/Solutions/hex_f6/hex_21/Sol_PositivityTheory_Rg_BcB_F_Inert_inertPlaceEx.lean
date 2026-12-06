-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Inert.inertPlaceEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:37:26.230486+00:00
-- url     : https://prove2.me/submissions/1401823b-7ae5-402f-b1ba-ca1af623929e

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_8d.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertA
import Theorems.hex_ca.hex_2b.Thm_PositivityTheory_Rg_BcB_F_Inert_InertPlacesInfinite_inertSet_infinite
import Theorems.hex_07.hex_73.Thm_PositivityTheory_Rg_BcB_F_Inert_InertPlacesInfinite_eq_of_liesOver
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_80.hex_81.Thm_GroundTheory_Global_HasDirichletDensity_union
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_61.hex_a1.Thm_PositivityTheory_Rg_BcB_F_Rig_eventually_isUnramU
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert
namespace PositivityTheory.Rg.BcB.F.Inert
theorem _root_.solution : InertPlaceEx := by
  intro E _ _ _ _ n π hπ Sec hSec X
  have hB : {w : HeightOneSpectrum (𝓞 E) | ¬ GlobalTheory.UnitaryBC.IsUnramU π w}.Finite :=
    Filter.eventually_cofinite.mp (PositivityTheory.Rg.BcB.F.Rig.eventually_isUnramU hπ)
  set T : Set (HeightOneSpectrum (𝓞 ↥(maximalRealSubfield E))) :=
    (fun w : HeightOneSpectrum (𝓞 E) => HeightOneSpectrum.under (𝓞 ↥(maximalRealSubfield E)) w) ''
      ((X : Set (GlobalTheory.BCT.Pl E)) ∪ {w | ¬ GlobalTheory.UnitaryBC.IsUnramU π w}) with hT
  have hTf : T.Finite := (X.finite_toSet.union hB).image _
  obtain ⟨v, hv, hvT⟩ := (InertPlacesInfinite.inertSet_infinite (E := E)).exists_notMem_finite hTf
  obtain ⟨⟨Q, hQp, hQo⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) v.asIdeal
  have hQb : Q ≠ ⊥ := by
    intro h0
    apply v.ne_bot
    rw [hQo.over, h0]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  let w0 : HeightOneSpectrum (𝓞 E) := ⟨Q, hQp, hQb⟩
  have hw0 : HeightOneSpectrum.under (𝓞 ↥(maximalRealSubfield E)) w0 = v :=
    HeightOneSpectrum.ext hQo.over.symm
  obtain ⟨u, ⟨huSec, huw⟩, -⟩ := hSec w0
  have huv : HeightOneSpectrum.under (𝓞 ↥(maximalRealSubfield E)) u = v := huw.trans hw0
  refine ⟨u, huSec, ?_, ?_, ?_⟩
  · intro huX
    exact hvT ⟨u, Or.inl huX, huv⟩
  · rintro ⟨u', hne, hu'⟩
    apply hne
    have h1 : u.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal huv).symm⟩
    have h2 : u'.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal (hu'.trans huv)).symm⟩
    exact InertPlacesInfinite.eq_of_liesOver hv h1 h2
  · by_contra hun
    exact hvT ⟨u, Or.inr hun, huv⟩
end PositivityTheory.Rg.BcB.F.Inert
