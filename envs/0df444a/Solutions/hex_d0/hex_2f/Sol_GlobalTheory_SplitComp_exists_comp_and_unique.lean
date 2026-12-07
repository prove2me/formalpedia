-- Prove2me | solution 1 for GlobalTheory.SplitComp.exists_comp_and_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:06.774227+00:00
-- url     : https://prove2.me/submissions/38d2058a-6e4f-4ebc-976e-1ae211975897

import Mathlib
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_66.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocCompSplit
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueSplitPlaceComponentDefiniteUnitary
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_CuspMult_isIrreducible_comp_mulEquiv
import Theorems.hex_bc.hex_b8.Thm_GlobalTheory_CuspRep_CompUniq_isotypic
import Theorems.hex_5c.hex_41.Thm_GlobalTheory_DefU_AutSub_isIrreducible_rep
import Theorems.hex_95.hex_36.Thm_GlobalTheory_DefU_exists_locComp_split
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c4.hex_b1.Thm_GlobalTheory_T_exists_continuous_retraction_onto_unitaryLocalPoints
import Theorems.hex_43.hex_50.Thm_GlobalTheory_T_splitPlace_unitaryLocalPoints_equiv_GL
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL
open GlobalTheory GlobalTheory.SplitComp
namespace GlobalTheory.SplitComp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ) (U : Submodule ℂ (UA E a → ℂ)), IsAutRepU U → ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → (∃ σ : SmIrr (GL (Fin a) (w.adicCompletion E)), IsCompAlong U (locU a w) ((cLoc w).comp (locU a w).subtype) σ.ρ) ∧ ∀ σ σ' : SmIrr (GL (Fin a) (w.adicCompletion E)), IsCompAlong U (locU a w) ((cLoc w).comp (locU a w).subtype) σ.ρ → IsCompAlong U (locU a w) ((cLoc w).comp (locU a w).subtype) σ'.ρ → Nonempty (σ.ρ.Equiv σ'.ρ) := by
  intro E _ _ _ a U hU w hw
  let π : GlobalTheory.DefU.AutSub E a := ⟨U, hU⟩
  refine ⟨?_, fun σ σ' hσ hσ' => ?_⟩
  · obtain ⟨σ, -, h, -⟩ := GlobalTheory.DefU.exists_locComp_split E a π w hw
    exact ⟨σ, h⟩
  · obtain ⟨e, he⟩ := GlobalTheory.T.splitPlace_unitaryLocalPoints_equiv_GL E a w hw
    obtain ⟨r, -, -, hr2⟩ := GlobalTheory.T.exists_continuous_retraction_onto_unitaryLocalPoints E a w
    set p : locU a w →* GL (Fin a) (w.adicCompletion E) := (cLoc w).comp (locU a w).subtype with hpdef
    have hp : p = e.toMulEquiv.toMonoidHom := MonoidHom.ext fun x => (he x).symm
    have hsurj : ∀ g, p (e.symm g) = g := fun g => by
      rw [hp]; exact e.apply_symm_apply g
    have hirr : ∀ τ : SmIrr (GL (Fin a) (w.adicCompletion E)), Representation.IsIrreducible (τ.ρ.comp p) := fun τ => by
      rw [hp]; exact GlobalTheory.CuspMult.isIrreducible_comp_mulEquiv τ.ρ e.toMulEquiv τ.irred
    have hmap : ∀ τ : SmIrr (GL (Fin a) (w.adicCompletion E)),
        IsCompAlong U (locU a w) p τ.ρ → ∃ F : Representation.IntertwiningMap (τ.ρ.comp p) (π.rep.comp (locU a w).subtype), F ≠ 0 := by
      rintro τ ⟨-, f, hf0, hfm, hf⟩
      refine ⟨⟨f.codRestrict π.V hfm, fun x => LinearMap.ext fun v => Subtype.ext (hf x v)⟩, fun h => hf0 ?_⟩
      exact LinearMap.ext fun v => congrArg Subtype.val (DFunLike.congr_fun h v)
    obtain ⟨F, hF⟩ := hmap σ hσ
    obtain ⟨F', hF'⟩ := hmap σ' hσ'
    obtain ⟨T⟩ := (GlobalTheory.CuspRep.CompUniq.isotypic (UA E a) (locU a w) π.V σ.V σ'.V π.rep (locU a w).subtype
      (σ.ρ.comp p) (σ'.ρ.comp p) π.isIrreducible_rep (hirr σ) (hirr σ')
      (fun g => ⟨r g, fun y => hr2 g y⟩) F hF).2 F' hF'
    refine ⟨Representation.Equiv.mk' ⟨T.toLinearEquiv.toLinearMap, fun g => ?_⟩ T.toLinearEquiv.invFun
      T.toLinearEquiv.left_inv T.toLinearEquiv.right_inv⟩
    have := T.isIntertwining' (e.symm g)
    rw [← hsurj g]
    exact this
end GlobalTheory.SplitComp
