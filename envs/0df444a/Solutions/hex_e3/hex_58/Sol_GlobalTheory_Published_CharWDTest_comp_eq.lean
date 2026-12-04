-- Prove2me | solution 1 for GlobalTheory.Published.CharWDTest.comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:51:10.287137+00:00
-- url     : https://prove2.me/submissions/ccaa0d31-6d5d-4090-a04a-f60b4e2bb17e

import Mathlib
import Definitions.hex_f4.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoldsFinite_b44be22535f24c65
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_27.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ExistsPrimeNotMem_160cf5b2e4b13dbf
import Theorems.hex_04.hex_a3.Thm_GlobalTheory_Published_CharWDTest_exists_prime_notMem
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dd.hex_a9.Thm_GlobalTheory_HeckeGal_IsGlobalArtin_exists_isLAdicOf
import Theorems.hex_df.hex_13.Thm_GlobalTheory_HeckeGal_IsLAdicOf_loc_away
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_9f.Thm_GlobalTheory_Published_ParamAboveModel_eq_loc
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne Polynomial TensorProduct Module
open GlobalTheory.Published.ParamAboveModel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharWDTest
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.Published.CharWDTest
theorem _root_.solution {art : Ideles E →* Gab E Ω} (hart : IsGlobalArtin art) {χ : HChar E} {n : (E →+* ℂ) → ℤ}
    (hn : IsAlgPos χ n) {ξ : (w.adicCompletion E)ˣ →* ℂˣ} (hξ : GlobalTheory.NPin.IsComp χ w ξ)
    {a a' : Weil h →* (w.adicCompletion E)ˣ} (ha : IsLocalArtin h a) (ha' : IsLocalArtin h a') :
    ξ.comp a = ξ.comp a' := by
  obtain rfl := eq_loc hξ
  obtain ⟨p, hp, hw⟩ := exists_prime_notMem w
  have := Fact.mk hp
  obtain ⟨ι⟩ : Nonempty (Qbar p ≃+* ℂ) := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex p
  obtain ⟨r, -, hr⟩ := hart.exists_isLAdicOf ι hn
  ext σ
  have h1 := hr.loc_away (Or.inl hw) _ _ (ha.glob art hart σ)
  have h2 := hr.loc_away (Or.inl hw) _ _ (ha'.glob art hart σ)
  exact ι.symm.injective (h1.symm.trans h2)
end GlobalTheory.Published.CharWDTest
