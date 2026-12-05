-- Prove2me | solution 1 for UpperTheory.Lit.Full.EmbCusp.exists_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:01.701032+00:00
-- url     : https://prove2.me/submissions/77a815f8-2e17-4cb3-8631-4e493e19212d

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_c7.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsJacQuot
import Theorems.hex_f5.hex_c8.Thm_UpperTheory_Lit_Full_EmbCusp_exists_mk
import Theorems.hex_8c.hex_c5.Thm_CrisRestriction_Bridge_CrisIncl_CrisRestrictionLemmas_exists_factor
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_db.hex_90.Thm_GlobalTheory_IwahoriInj_exists_factor
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_53.hex_c7.Thm_GlobalTheory_UnitaryLieComplexification_exists_mk
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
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
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbCusp
variable {G H V Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace UpperTheory.Lit.Full.EmbCusp
theorem _root_.solution {τ : Representation ℂ G Y} {μ : Representation ℂ G V} (hl : HasFiniteLength μ)
    (h : IsSubquotient τ μ) :
    ∃ K : Subrepresentation μ, IsSubquotient τ (subQuot ⊤ K) ∧ NoProper τ (subQuot ⊤ K) := by
  haveI := ((hasFiniteLength_iff_wellFounded μ).1 hl).1
  have h0 : IsSubquotient τ (subQuot ⊤ (⊥ : Subrepresentation μ)) := by
    obtain ⟨q, -, hq⟩ := exists_mk (⊥ : Subrepresentation μ)
    exact h.trans (.of_injective q ((injective_iff_map_eq_zero _).2 fun v hv => (hq v).1 hv))
  obtain ⟨K, hK, hmax⟩ := (wellFounded_gt (α := Subrepresentation μ)).has_min
    {K | IsSubquotient τ (subQuot ⊤ K)} ⟨⊥, h0⟩
  refine ⟨K, hK, fun U _ _ ν f hf hni hs => ?_⟩
  obtain ⟨p, hp, hpK⟩ := exists_mk K
  obtain ⟨p', hp', hpK'⟩ := exists_mk (f.comp p).ker
  obtain ⟨l, hl⟩ := exists_factor p'.toLinearMap (f.comp p).toLinearMap fun v hv => (hpK' v).1 hv
  have hl' : ∀ v, l (p' v) = f (p v) := hl
  let L : (subQuot ⊤ (f.comp p).ker).IntertwiningMap ν := ⟨l, fun g => LinearMap.ext fun x => by
    obtain ⟨v, rfl⟩ := hp' x
    show l (subQuot ⊤ (f.comp p).ker g (p' v)) = ν g (l (p' v))
    rw [← p'.isIntertwining, hl', hl', p.isIntertwining, f.isIntertwining]⟩
  have hL : Function.Surjective L := fun u => by
    obtain ⟨x, rfl⟩ := hf u
    obtain ⟨v, rfl⟩ := hp x
    exact ⟨p' v, hl' v⟩
  refine hmax _ (hs.trans (.of_surjective L hL)) (lt_of_le_not_ge (fun v hv => ?_) fun hle => hni ?_)
  · show f (p v) = 0
    rw [(hpK v).2 hv, map_zero]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨v, rfl⟩ := hp x
    exact (hpK v).2 (hle (show v ∈ (f.comp p).ker from hx))
end UpperTheory.Lit.Full.EmbCusp
