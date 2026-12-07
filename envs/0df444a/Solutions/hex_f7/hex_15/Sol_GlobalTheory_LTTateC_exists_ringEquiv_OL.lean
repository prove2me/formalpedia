-- Prove2me | solution 1 for GlobalTheory.LTTateC.exists_ringEquiv_OL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:42:59.900491+00:00
-- url     : https://prove2.me/submissions/30153be4-f58a-4c38-8f5a-ac2fddcd7ea8

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_LTTateC_norm_le_one_iff
import Theorems.hex_11.hex_44.Thm_GlobalTheory_LTTateC_mem_integer_iff
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.BasicNotions.Examples₂.LB GlobalTheory.LocDict
open Filter Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 E)}
variable {Ω : Type} [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
namespace GlobalTheory.LTTateC
theorem _root_.solution {K : FinExt l} (j : w.adicCompletion E →+* Om l) (hj : Continuous j)
    (k : w.adicCompletion E ≃+* ↥K.1) (hk : ∀ x, ((k x : ↥K.1) : Om l) = j x) :
    ∃ e : 𝒪[w.adicCompletion E] ≃+* ↥(OL K), ∀ x, ((e x : ↥(OL K)) : ↥K.1) = k x := by
  have H : ∀ x, k x ∈ OL K ↔ x ∈ 𝒪[w.adicCompletion E] := fun x => by
    rw [mem_OL, hk, norm_le_one_iff j hj, mem_integer_iff]
  refine ⟨RingEquiv.ofBijective (((k : w.adicCompletion E →+* ↥K.1).comp (𝒪[w.adicCompletion E]).subtype).codRestrict
    (OL K) fun x => (H x).2 x.2) ⟨fun x y h => ?_, fun y => ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext (k.injective (congrArg Subtype.val h))
  · refine ⟨⟨k.symm y, (H _).1 ?_⟩, Subtype.ext (k.apply_symm_apply _)⟩
    rw [k.apply_symm_apply]
    exact y.2
end GlobalTheory.LTTateC
