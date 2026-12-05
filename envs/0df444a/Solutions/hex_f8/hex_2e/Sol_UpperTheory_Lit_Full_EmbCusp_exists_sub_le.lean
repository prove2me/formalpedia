-- Prove2me | solution 1 for UpperTheory.Lit.Full.EmbCusp.exists_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:03.488151+00:00
-- url     : https://prove2.me/submissions/a5c1fdf6-478b-423a-ab22-509a4dda1012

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
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
namespace UpperTheory.Lit.Full.EmbCusp
theorem _root_.solution {G V U W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] {A : Representation ℂ G W} {ρ₁ : Representation ℂ G U}
    {ρ : Representation ℂ G V} (ι : ρ₁.IntertwiningMap ρ) (hι : Function.Injective ι) (h : IsSubquotient A ρ₁) :
    ∃ (S : Subrepresentation ρ) (f : S.toRepresentation.IntertwiningMap A), Function.Surjective f ∧
      ∀ v ∈ S.toSubmodule, ∃ u, ι u = v := by
  obtain ⟨S, f, hf⟩ := h
  let e := Submodule.equivMapOfInjective ι.toLinearMap hι S.toSubmodule
  refine ⟨subMap ι S, ⟨f.toLinearMap ∘ₗ e.symm.toLinearMap, fun g => LinearMap.ext fun v => ?_⟩,
    hf.comp e.symm.surjective, ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective v
    show f (e.symm _) = A g (f (e.symm (e w)))
    rw [e.symm_apply_apply, ← f.isIntertwining]
    congr 1
    refine e.symm_apply_eq.2 ?_
    exact Subtype.ext (ι.isIntertwining _ _ g w).symm
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩
end UpperTheory.Lit.Full.EmbCusp
