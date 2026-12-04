-- Prove2me | solution 1 for GlobalTheory.exists_datum_sum_and_all_signatures
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:02:02.404497+00:00
-- url     : https://prove2.me/submissions/093b49d6-dc61-4791-a660-ab7f66069d1b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermitianDatumDirectPower
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Theorems.hex_73.hex_6a.Thm_GlobalTheory_DatumSum_finrank_cyclotomic_twenty_eight
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D D' : Datum H), ∃ (D'' : Datum H) (e : D''.La ≃ₗ[𝓞 E] D.La × D'.La), D''.p = D.p + D'.p ∧ D''.q = D.q + D'.q ∧ ∀ x y, D''.EF x y = D.EF (e x).1 (e y).1 + D'.EF (e x).2 (e y).2) ∧ ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E), 2 < Module.finrank ℚ E ∧ ∀ p q : ℕ, ∃ D : Datum H, D.p = p ∧ D.q = q := by
  refine ⟨fun E _ _ _ H D D' => ⟨DatumSum.sumDatum D D', LinearEquiv.refl (𝓞 E) (D.La × D'.La), rfl, rfl,
    fun x y => DatumSum.sumForm_apply D.EF D'.EF x y⟩, ?_⟩
  refine ⟨CM.CyclotomicTwentyEight.CyclotomicFieldTwentyEight, inferInstance, inferInstance, inferInstance, CM.CyclotomicTwentyEight.host, ?_, fun p q => ?_⟩
  · rw [DatumSum.finrank_cyclotomic_twenty_eight]; norm_num
  · obtain ⟨D, hp, hq⟩ := CM.CyclotomicTwentyEight.exists_datum
    refine ⟨DatumSum.sumDatum (powDatum D p) (powDatum (CM.oppDatum D) q), ?_, ?_⟩
    · change p * D.p + q * D.q = p
      simp [hp, hq]
    · change p * D.q + q * D.p = q
      simp [hp, hq]
end GlobalTheory
