-- Prove2me | solution 1 for GlobalTheory.MeanDual.covol_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:01:18.454878+00:00
-- url     : https://prove2.me/submissions/32bc22b9-3465-417c-bc46-fe6a757a48e4

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual
namespace GlobalTheory.MeanDual
theorem _root_.solution {G : Type} [Mul G] [MeasurableSpace G] (Γ Γ' : Set G) (μ : Measure G) (U : Set G)
    (hU : MeasurableSet U) (φ : G → G) (hφ : MeasurePreserving φ (μ.restrict U) (μ.restrict U))
    (hφU : ∀ x ∈ U, φ x ∈ U) (f f' : G → ENNReal) (hf : ∀ x ∈ U, f x = f' (φ x))
    (hm : Measurable (U.indicator f'))
    (hΓ : ∀ γ' ∈ Γ', ∃ γ ∈ Γ, ∀ x ∈ U, γ * x ∈ U ∧ φ (γ * x) = γ' * φ x) :
    covol Γ (μ.withDensity f) U ≤ covol Γ' (μ.withDensity f') U := by
  unfold covol
  refine le_iInf fun D' => le_iInf fun hD' => le_iInf fun hc => ?_
  have hD : MeasurableSet (φ ⁻¹' D' ∩ U) := (hφ.measurable hD').inter hU
  refine iInf_le_of_le (φ ⁻¹' D' ∩ U) (iInf_le_of_le hD (iInf_le_of_le ?_ ?_))
  · intro x hx
    obtain ⟨γ', hγ', hx'⟩ := hc (φ x) (hφU x hx)
    obtain ⟨γ, hγ, H⟩ := hΓ γ' hγ'
    exact ⟨γ, hγ, by rw [Set.mem_preimage, (H x hx).2]; exact hx', (H x hx).1⟩
  · rw [withDensity_apply _ hD, withDensity_apply _ hD']
    calc ∫⁻ x in φ ⁻¹' D' ∩ U, f x ∂μ
        = ∫⁻ x in φ ⁻¹' D' ∩ U, U.indicator f' (φ x) ∂μ :=
          setLIntegral_congr_fun hD fun x hx => by
            rw [Set.indicator_of_mem (hφU x hx.2), hf x hx.2]
      _ = ∫⁻ x in φ ⁻¹' D', U.indicator f' (φ x) ∂(μ.restrict U) := by
          rw [Measure.restrict_restrict (hφ.measurable hD')]
      _ = ∫⁻ x in D', U.indicator f' x ∂(μ.restrict U) := hφ.setLIntegral_comp_preimage hD' hm
      _ ≤ ∫⁻ x in D', f' x ∂μ :=
          lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
            (Set.indicator_le_self _ _)
end GlobalTheory.MeanDual
