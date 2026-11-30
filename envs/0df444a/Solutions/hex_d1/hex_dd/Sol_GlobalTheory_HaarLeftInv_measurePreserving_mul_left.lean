-- Prove2me | solution 1 for GlobalTheory.HaarLeftInv.measurePreserving_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:16:42.1671+00:00
-- url     : https://prove2.me/submissions/c5f50a9e-01c3-47ce-875b-b53d3b6b40b7

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Theorems.hex_31.hex_78.Thm_GlobalTheory_HaarLeftInv_det_leftMul
import Theorems.hex_71.hex_38.Thm_GlobalTheory_HaarLeftInv_detNorm_mul
import Theorems.hex_7b.hex_24.Thm_GlobalTheory_HaarLeftInv_continuous_detNorm
import Theorems.hex_61.hex_04.Thm_GlobalTheory_HaarLeftInv_isAddHaar_volume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.HaarLeftInv
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.HaarLeftInv
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (j : ℕ) (a : MatInf E j), 0 < detNorm E j a → MeasurableEmbedding (fun g : MatInf E j => a * g) ∧ MeasurePreserving (fun g : MatInf E j => a * g) (haarGL E j) (haarGL E j) := by
  intro E _ _ j a ha
  have : (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)).IsAddHaarMeasure :=
    isAddHaar_volume E j
  have hdet0 : LinearMap.det (leftMul E j a) ≠ 0 := by
    rw [det_leftMul]
    exact pow_ne_zero _ ha.ne'
  have hemb : MeasurableEmbedding ⇑(leftMul E j a) :=
    ((LinearMap.toContinuousLinearMap (leftMul E j a)).toContinuousLinearEquivOfDetNeZero
      hdet0).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpos : 0 < (detNorm E j a)⁻¹ ^ j := pow_pos (inv_pos.mpr ha) j
  have hmap : Measure.map (leftMul E j a) (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)) =
      ENNReal.ofReal ((detNorm E j a)⁻¹ ^ j) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet0, det_leftMul, ← inv_pow,
      abs_of_pos hpos]
  have hc0 : ENNReal.ofReal ((detNorm E j a)⁻¹ ^ j) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hctop : ENNReal.ofReal ((detNorm E j a)⁻¹ ^ j) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hρ : Measurable fun x : InfinitePlace E → Fin j → Fin j → ℂ =>
      ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j) :=
    (((continuous_detNorm E j).measurable.inv).pow_const j).ennreal_ofReal
  have hρf : ∀ x : InfinitePlace E → Fin j → Fin j → ℂ,
      ENNReal.ofReal ((detNorm E j (leftMul E j a x))⁻¹ ^ j) =
        ENNReal.ofReal ((detNorm E j a)⁻¹ ^ j) * ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j) := by
    intro x
    have hx : detNorm E j (leftMul E j a x) = detNorm E j a * detNorm E j x := detNorm_mul E j a x
    rw [hx, mul_inv, mul_pow, ENNReal.ofReal_mul hpos.le]
  have hV : Measure.map (leftMul E j a)
      ((volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)).withDensity
        fun x => ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j)) =
      (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)).withDensity
        fun x => ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j) := by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, withDensity_apply _ (hemb.measurable hs),
      withDensity_apply _ hs]
    calc ∫⁻ x in ⇑(leftMul E j a) ⁻¹' s, ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j)
        = (ENNReal.ofReal ((detNorm E j a)⁻¹ ^ j))⁻¹ *
            ∫⁻ x in ⇑(leftMul E j a) ⁻¹' s,
              ENNReal.ofReal ((detNorm E j (leftMul E j a x))⁻¹ ^ j) := by
          simp_rw [hρf]
          rw [lintegral_const_mul' _ _ hctop, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop,
            one_mul]
      _ = (ENNReal.ofReal ((detNorm E j a)⁻¹ ^ j))⁻¹ *
            ∫⁻ y in s, ENNReal.ofReal ((detNorm E j y)⁻¹ ^ j) ∂(Measure.map (leftMul E j a) volume) := by
          rw [setLIntegral_map hs hρ hemb.measurable]
      _ = ∫⁻ y in s, ENNReal.ofReal ((detNorm E j y)⁻¹ ^ j) := by
          rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  exact ⟨hemb, hemb.measurable, hV⟩
end GlobalTheory.HaarLeftInv
