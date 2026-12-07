-- Prove2me | solution 1 for GlobalTheory.DelGlob.Inh.realises_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:36.03167+00:00
-- url     : https://prove2.me/submissions/38b8e1e7-c869-4095-b510-b89f2fdb7f47

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocExtProper
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Theorems.hex_1a.hex_30.Thm_GlobalTheory_DelGlob_Inh_gInd_self
import Theorems.hex_c9.hex_2c.Thm_GlobalTheory_DelGlob_Inh_trW_char
import Theorems.hex_ce.hex_0f.Thm_GlobalTheory_DelGlob_Inh_fcorr_self
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d7.hex_9b.Thm_GlobalTheory_DelEps_trW_indOf_self
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6e.hex_2e.Thm_GlobalTheory_localArtinExists_holds
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob
variable {Ω : Type} [Field Ω]
attribute [instance] GTerm.fld GTerm.nf GTerm.alg GTerm.cl GTerm.algK GTerm.tow
open GlobalTheory.DelGlob.Inh
variable {L : Type} [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 L)}
namespace GlobalTheory.DelGlob.Inh
theorem _root_.solution (h : IsPlaceOver A w) (χ : G L Ω →* ℂˣ) (op : IsOpen (χ.ker : Set (G L Ω))) (n : ℤ) :
    Realises (GTerm.self χ op n) (fun u => selfTerm h χ op n u.1 ((under_self u.1).symm.trans u.2)) (fun _ => 1)
      (fun _ => RingEquiv.refl _) := by
  have hs : Subsingleton ((GTerm.self χ op n).Over w) := ⟨fun u u' => Subtype.ext
    (((under_self u.1).symm.trans u.2).trans ((under_self u'.1).symm.trans u'.2).symm)⟩
  let _ : Unique ((GTerm.self χ op n).Over w) := { default := ⟨w, under_self w⟩, uniq := fun _ => hs.elim _ _ }
  refine ⟨fun ⟨u, hu⟩ => ?_, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun σ => ?_, fun σ => ?_⟩
  · obtain rfl : u = w := (under_self u).symm.trans hu
    exact fcorr_self h
  · rw [finsum_unique]
    refine (gInd_self χ σ).trans (Eq.symm ?_)
    refine (trW_indOf_self _ _ σ).trans ((trW_char h _ _ σ).trans ?_)
    exact congrArg Units.val ((hk_spec χ op).1 A w h _ (GlobalTheory.localArtinExists_holds L Ω A w h).choose_spec σ)
  · rw [finsum_unique]
    refine (gInd_self (1 : G L Ω →* ℂˣ) (σ : G L Ω)).trans (Eq.symm ?_)
    exact (trW_indOf_self (1 : Weil h →* ℂˣ) (isSmooth_one h) σ).trans (trW_char h 1 (isSmooth_one h) σ)
end GlobalTheory.DelGlob.Inh
