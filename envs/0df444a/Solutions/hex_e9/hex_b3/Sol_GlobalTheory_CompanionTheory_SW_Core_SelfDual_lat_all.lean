-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.lat_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:28.584633+00:00
-- url     : https://prove2.me/submissions/8cfd892e-46db-4fe2-a6d3-757da746708e

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
import Theorems.hex_b7.hex_8b.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_isCompact_of_relIndex
import Theorems.hex_71.hex_50.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_ohG_le_MG
import Theorems.hex_6d.hex_43.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_relIndex_MG
import Theorems.hex_3e.hex_6c.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_coe_lat
import Theorems.hex_c5.hex_f9.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_perp_lat
import Theorems.hex_df.hex_69.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_perp_perp_lat
import Theorems.hex_42.hex_cb.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_kap_sq
import Theorems.hex_15.hex_19.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_kap_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6d.hex_08.Thm_GlobalTheory_CompanionTheory_SW_CofinalDual_measure_eq_relIndex_mul
import Theorems.hex_3f.hex_62.Thm_GlobalTheory_T_adelic_haar_measure_scaling
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_b0.hex_01.Thm_PI_VolStabS_measure_eq_relIndex_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups nonZeroDivisors Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable {ψ : AddChar (A F) ℂ}
variable [MeasurableSpace (A F)] [BorelSpace (A F)]
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
theorem _root_.solution (hψ : IsStdChar F ψ) (lf : Measure (A F)) (hlf : lf.IsAddHaarMeasure)
    (h1 : lf (Oh F) = 1) {c : F} (hc : c ≠ 0) :
    IsCompact (lat c : Set (A F)) ∧ IsOpen (lat c : Set (A F)) ∧
      IsCompact (perp (fun x y => ψ (x * y)) (lat c : Set (A F))) ∧
      IsOpen (perp (fun x y => ψ (x * y)) (lat c : Set (A F))) ∧
      perp (fun x y => ψ (x * y)) (perp (fun x y => ψ (x * y)) (lat c : Set (A F))) ⊆
        (lat c : Set (A F)) ∧
      (ENNReal.ofReal (kap F) • lf) (lat c : Set (A F)) *
        (ENNReal.ofReal (kap F) • lf) (perp (fun x y => ψ (x * y)) (lat c : Set (A F))) = 1 := by
  obtain ⟨hlc, hsc, ht2, hcpt, hop, -⟩ := GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F
  have hne : (ohG F).relIndex (MG ψ) ≠ 0 := by
    rw [relIndex_MG hψ]
    exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hMc : IsCompact (MG ψ : Set (A F)) := isCompact_of_relIndex (ohG_le_MG hψ) hne hcpt
  have hMo : IsOpen (MG ψ : Set (A F)) := AddSubgroup.isOpen_mono (ohG_le_MG hψ) hop
  have hMm : lf (MG ψ : Set (A F)) = ((discr F).natAbs : ℝ≥0∞) := by
    have h := PI.VolStabS.measure_eq_relIndex_mul lf (ohG F) (MG ψ) (ohG_le_MG hψ)
      hMo.measurableSet hop.measurableSet hne
    rw [h, relIndex_MG hψ]
    have h1' : lf (ohG F : Set (A F)) = 1 := h1
    rw [h1', mul_one]
  have hci : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hs := (GlobalTheory.T.adelic_haar_measure_scaling F lf hlf h1).1
  refine ⟨?_, ?_, ?_, ?_, perp_perp_lat hψ hc, ?_⟩
  · rw [coe_lat]
    exact hcpt.image (sc c hc).continuous
  · rw [coe_lat]
    exact (sc c hc).isOpenMap _ hop
  · rw [perp_lat hc]
    exact hMc.image (sc c⁻¹ hci).continuous
  · rw [perp_lat hc]
    exact (sc c⁻¹ hci).isOpenMap _ hMo
  · rw [perp_lat hc, coe_lat, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      hs c hc _ hop.measurableSet, hs c⁻¹ hci _ hMo.measurableSet, h1, hMm, mul_one]
    have hr : 0 < |((Algebra.norm ℚ c : ℚ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hc)
    have hinv : |((Algebra.norm ℚ c⁻¹ : ℚ) : ℝ)|⁻¹ = |((Algebra.norm ℚ c : ℚ) : ℝ)| := by
      have hn : Algebra.norm ℚ c⁻¹ * Algebra.norm ℚ c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      rw [eq_inv_of_mul_eq_one_left hn, Rat.cast_inv, abs_inv, inv_inv]
    have hD : ((discr F).natAbs : ℝ≥0∞) = ENNReal.ofReal |(discr F : ℝ)| := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_natAbs, Int.cast_abs]
    rw [hinv, hD]
    generalize |((Algebra.norm ℚ c : ℚ) : ℝ)| = r at hr
    have hk : 0 ≤ kap F := kap_pos.le
    have e : kap F * r⁻¹ * (kap F * (r * |(discr F : ℝ)|)) = 1 := by
      calc _ = (kap F ^ 2 * |(discr F : ℝ)|) * (r⁻¹ * r) := by ring
        _ = 1 := by rw [kap_sq, inv_mul_cancel₀ hr.ne', one_mul]
    calc _ = ENNReal.ofReal (kap F * r⁻¹ * (kap F * (r * |(discr F : ℝ)|))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hk (inv_nonneg.2 hr.le)), ENNReal.ofReal_mul hk,
            ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hr.le]
      _ = 1 := by rw [e, ENNReal.ofReal_one]
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
