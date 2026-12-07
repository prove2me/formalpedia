-- Prove2me | Theorems.hex_16.hex_2d.Thm_P2M_GlobalTheory_LTTateC_hasSum__O_a3b85c698c06
-- name    : P2M_GlobalTheory_LTTateC_hasSum__O_a3b85c698c06
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:50:59.578579+00:00
-- url     : https://prove2.me/theorems/162d5daa-0fd6-5581-a1b1-7774cb08953b
-- title:
--   P2 M Global Theory LTTate C has Sum  O a3b85c698c06: P2 M Global Theory LTTate C has Sum  O a3b85c698c06
-- statement:
--   The P2 M Global Theory LTTate C has Sum  O a3b85c698c06 construction uses the P2 M Global Theory LTTate C has Sum  O a3b85c698c06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L393-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L393-L506

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open NumberField IsDedekindDomain ValuativeRel Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.BasicNotions.Examples₂.LB
open GlobalTheory.LocDict GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Prism GlobalTheory.LTTilt GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 E)}
variable {Ω : Type} [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
set_option maxHeartbeats 1600000

theorem P2M_GlobalTheory_LTTateC_hasSum__O_a3b85c698c06 (h : IsPlaceOver A w) (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hB : GlobalTheory.Pst.Induces Bw)
    (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a)
    (k : w.adicCompletion E ≃+* ↥Bw.Kw.1)
    (hkE : ∀ x : E, ((k (algebraMap E _ x) : ↥Bw.Kw.1) : Om l) = Bw.j (algebraMap E Ω x))
    (e : 𝒪[w.adicCompletion E] ≃+* ↥(OL Bw.Kw)) (he : ∀ x, ((e x : ↥(OL Bw.Kw)) : ↥Bw.Kw.1) = k x)
    {π : ↥(OL Bw.Kw)} (hπ : Irreducible π) (c : Dec (F := E) A →* (w.adicCompletion E)ˣ)
    (hc : Continuous fun g => ((c g : (w.adicCompletion E)ˣ) : w.adicCompletion E))
    (hcW : ∀ σ : Weil h, ((c ⟨σ, Weil_le_Dec h σ.2⟩ : (w.adicCompletion E)ˣ) : w.adicCompletion E) =
      (a σ : w.adicCompletion E) * (e.symm π : w.adicCompletion E) ^ deg σ)
    {F : PowerSeries ↥(OL Bw.Kw)} (hF : IsLubinTateSeries π F) {v : ℕ → OC l}
    (hS : ∀ n, HasSum (fun i => ((intToOC Bw.Kw (PowerSeries.coeff i F) * v (n + 1) ^ i : OC l) : ℂ_[l]))
      (v n : ℂ_[l])) (h0 : v 0 = 0) (g : ↥(GK Bw.Kw)) (u : ↥(OL Bw.Kw))
    (hu : (e.symm u : w.adicCompletion E) = c (Bw.e.symm g)) (n : ℕ) :
    HasSum (fun i => ((intToOC Bw.Kw (PowerSeries.coeff i (lubinTateHom hπ hF hF u).toPowerSeries) *
      v n ^ i : OC l) : ℂ_[l])) ((Per.σO (g : GQ l) (v n) : OC l) : ℂ_[l]) := by sorry

alias «GlobalTheory».«LTTateC».«hasSum_σO» := P2M_GlobalTheory_LTTateC_hasSum__O_a3b85c698c06
