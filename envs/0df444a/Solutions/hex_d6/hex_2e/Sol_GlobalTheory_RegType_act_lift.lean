-- Prove2me | solution 1 for GlobalTheory.RegType.act_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:34:32.943015+00:00
-- url     : https://prove2.me/submissions/df68df05-97de-4738-9b85-4436d5fbb226

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfIsSubquotient
import Definitions.hex_b1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfRepIsoLeft
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameParameterCoupled
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Definitions.hex_64.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalCompGeneralLinearGroupMapOfFieldE
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedAbsValueLocalFieldUnitMapHomeomorph
import Definitions.hex_47.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionCompGeneralLinearGroupMapOfFie
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRecLawsSuppUnitSurj
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LabLPIsLabelActK
import Definitions.hex_0c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGLStatement
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteFieldStatement
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterOfPolynomialOfCuspidalLabelStatement
import Definitions.hex_e3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceHarishChandraInducedEqProductCharactersStatement
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConstituentHarishChandraRepIffPairingNeZeroStatement
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionLabelOfLabelMapLabelStatement
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularLocalOfDepthZero
import Theorems.hex_c4.hex_b4.Thm_GlobalTheory_RegType_val_int_le
import Theorems.hex_2f.hex_9a.Thm_GlobalTheory_RegType_val_int_lt
import Theorems.hex_80.hex_f3.Thm_Formalism_DivisionValues_exponent_index_lattice_coe_natCast
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9f.hex_14.Thm_GlobalTheory_FinWeilO_XF_coe_sub
import Theorems.hex_b0.hex_df.Thm_GlobalTheory_GoodCharsCompare_FullGood_change
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1d.hex_1f.Thm_GlobalTheory_PeriodDvd_val_mul
import Theorems.hex_5a.hex_26.Thm_GlobalTheory_StepData_IntM_mul_maxM
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegType
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitRead GlobalTheory.PendOf ValuativeRel GlobalTheory.StepData
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {g : ℕ} [Fact g.Prime] {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)}
  (hw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal) (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hw hi
namespace GlobalTheory.RegType
theorem _root_.solution {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) {x : V} (hx : IsLevelOne π x)
    (k : GL (Fin n) ℤ_[g]) (h : GL (Fin n) (w.adicCompletion E)) (hh : IsLiftN (red g n k) h) :
    π h x = π (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n k)) x := by
  set K := Matrix.GeneralLinearGroup.map i.toRingHom (inc g n k) with hK
  have h1 : IntM (K⁻¹).val := fun a b => by
    rw [hK, ← map_inv, ← map_inv]
    exact val_int_le i hi ((k⁻¹).val a b)
  have h2 : MaxM (h.val - K.val) := fun a b => by
    have e1 := hh a b
    rw [dif_pos ⟨a.2, b.2⟩] at e1
    have e2 := val_int_lt hw i hi ((((red g n k).val a b).val : ℤ_[g]) - k.val a b) (by
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]; rfl)
    have e3 := Valuation.map_add_lt _ e1 e2
    convert e3 using 2
    rw [PadicInt.coe_sub, map_sub, PadicInt.coe_natCast, map_natCast, Matrix.sub_apply]
    change _ - i (k.val a b : ℚ_[g]) = _
    ring
  have h3 : π (K⁻¹ * h) x = x := hx _ fun a b => by
    have e := h1.mul_maxM h2 a b
    rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.sub_apply,
      Matrix.one_apply] at e
    exact e
  conv_rhs => rw [← h3]
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
end GlobalTheory.RegType
