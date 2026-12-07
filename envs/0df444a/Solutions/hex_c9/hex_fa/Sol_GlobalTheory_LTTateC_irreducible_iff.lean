-- Prove2me | solution 1 for GlobalTheory.LTTateC.irreducible_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:23:43.595235+00:00
-- url     : https://prove2.me/submissions/b2dc5798-71b3-423e-afeb-4c198655e94b

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_11.hex_44.Thm_GlobalTheory_LTTateC_mem_integer_iff
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_LTTateC_isUnit_integer_iff
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
namespace GlobalTheory.LTTateC
theorem _root_.solution (x : 𝒪[w.adicCompletion E]) :
    Irreducible x ↔ Valued.v (x : w.adicCompletion E) = WithZero.exp (-1 : ℤ) := by
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have key : ∀ y : 𝒪[w.adicCompletion E], Valued.v (y : w.adicCompletion E) = WithZero.exp (-1 : ℤ) →
      Irreducible y := by
    intro y hy
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [isUnit_integer_iff, hy] at hu
      exact hlt.ne hu
    · rw [isUnit_integer_iff, isUnit_integer_iff]
      have ha := (mem_integer_iff _).1 a.2
      have hb := (mem_integer_iff _).1 b.2
      rw [hab, Subring.coe_mul, map_mul] at hy
      generalize Valued.v (a : w.adicCompletion E) = s at *
      generalize Valued.v (b : w.adicCompletion E) = t at *
      have hs : s ≠ 0 := fun h0 => by rw [h0, zero_mul] at hy; exact WithZero.exp_ne_zero hy.symm
      have ht : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy; exact WithZero.exp_ne_zero hy.symm
      obtain ⟨m, rfl⟩ : ∃ m, s = WithZero.exp m := ⟨_, (WithZero.exp_log hs).symm⟩
      obtain ⟨m', rfl⟩ : ∃ m, t = WithZero.exp m := ⟨_, (WithZero.exp_log ht).symm⟩
      rw [← WithZero.exp_add, WithZero.exp_inj] at hy
      rw [← WithZero.exp_zero, WithZero.exp_le_exp] at ha hb
      rw [← WithZero.exp_zero, WithZero.exp_inj, WithZero.exp_inj]
      omega
  refine ⟨fun hx => ?_, key x⟩
  obtain ⟨p, hp⟩ := w.valuation_exists_uniformizer E
  have hv : Valued.v (algebraMap E (w.adicCompletion E) p) = WithZero.exp (-1 : ℤ) := by
    rw [← hp]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w p
  let p' : 𝒪[w.adicCompletion E] := ⟨algebraMap E _ p, (mem_integer_iff _).2 (hv.trans_lt hlt).le⟩
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible _ (key p' hv) hx
  rw [← hu, Subring.coe_mul, map_mul, (isUnit_integer_iff _).1 u.isUnit, mul_one]
  exact hv
end GlobalTheory.LTTateC
