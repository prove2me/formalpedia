-- Prove2me | solution 1 for GlobalTheory.ElemAtStates.elem_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T09:56:17.588664+00:00
-- url     : https://prove2.me/submissions/774c6a01-dc65-4041-9b3c-5dc1f151ba08

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarMemIntegralLatticeStatement
import Definitions.hex_25.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentIntegralValuedStatement
import Definitions.hex_e3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AuxiliaryPlacesSplitStatement
import Definitions.hex_f7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationFixedLatticeStatement
import Definitions.hex_ce.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersEmbeddingFixedStatement
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormElementCongruenceStatement
import Definitions.hex_da.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRayPrimeOfNormIntegerCongruentOneStatement
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimeHostIntegral
import Theorems.hex_a6.hex_4b.Thm_GlobalTheory_ElemAtStates_allSt_and
import Theorems.hex_ad.hex_a6.Thm_GlobalTheory_ElemAtStates_allSt_mono
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_8a.hex_98.Thm_GlobalTheory_T_auxiliary_places_split
import Theorems.hex_4d.hex_eb.Thm_GlobalTheory_T_exists_norm_element_congruence
import Theorems.hex_96.hex_94.Thm_GlobalTheory_T_exponent_integral_valued
import Theorems.hex_6c.hex_64.Thm_GlobalTheory_T_isRayPrime_of_norm_integer_congruent_one
import Theorems.hex_1e.hex_e2.Thm_GlobalTheory_T_ring_of_integers_embedding_fixed
import Theorems.hex_fd.hex_89.Thm_GlobalTheory_T_star_mem_integral_lattice
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_T_valuation_fixed_lattice
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open GlobalTheory GlobalTheory.ElemAtStates
namespace GlobalTheory.ElemAtStates
theorem _root_.solution : PrN → AllSt fun _ _ _ _ _ _ x => Elem (Dof x) ∧ ValLL0 (Dof x) (cfOf x) ∧ (Function.Injective (Dof x).what₂.OtoLL ∧ ∃ F : Subfield (Dof x).what₂.LL, ∀ y, y ∈ (Dof x).what₂.OtoLL.range ↔ y ∈ F ∧ IsIntegral ℤ y) ∧ ∃ (h : HostTied (Dof x)) (jE : (Dof x).host.E →+* Qb), (∀ y, jE y = h.fr.j y) ∧ ∀ k, IsRayPrime (GlobalTheory.HeightCounting.KQbar (Dof x) jE) ((Dof x).host.QS * (Dof x).host.q * (Dof x).host.d) ((Dof x).host.g k) := by
  intro hP
  have h := allSt_and (allSt_and (allSt_and (GlobalTheory.T.star_mem_integral_lattice hP) (GlobalTheory.T.exponent_integral_valued hP)) (allSt_and (GlobalTheory.T.auxiliary_places_split hP) (GlobalTheory.T.valuation_fixed_lattice hP)))
    (allSt_and (GlobalTheory.T.ring_of_integers_embedding_fixed hP) (GlobalTheory.T.exists_norm_element_congruence hP))
  refine allSt_mono h ?_
  rintro K B f T w P x ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
  refine ⟨⟨h1, h2, h3⟩, h4, h5, ?_⟩
  obtain ⟨hT⟩ := HostTied.exists (Dof x)
  exact ⟨hT, hT.fr.j.toRingHom, fun y => rfl, fun k => GlobalTheory.T.isRayPrime_of_norm_integer_congruent_one (Dof x) k _ (h6 k).1 (h6 k).2⟩
end GlobalTheory.ElemAtStates
