-- Prove2me | solution 1 for Ad3.GA.unipotentTranslateContinuity.setIntegral_tsum_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:19.462902+00:00
-- url     : https://prove2.me/submissions/cdc7f301-c40a-4fce-8519-9ddcdce8dd70

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain
import Theorems.hex_1b.hex_aa.Thm_GroundTheory_Automorphic_FourierWhittaker_vecMeasure_vecDomain
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]
namespace Ad3.GA.unipotentTranslateContinuity
theorem _root_.solution {ι : Type*} [Fintype ι] {α : Type*} [Countable α]
    (F : α → (ι → 𝔸[ℚ]) → ℂ) (hc : ∀ q, Continuous (F q)) (b : α → ℝ) (hb : Summable b)
    (hle : ∀ q, ∀ y ∈ vecDomain ℚ ι, ‖F q y‖ ≤ b q) :
    ∫ y in vecDomain ℚ ι, ∑' q, F q y ∂vecMeasure ℚ ι =
      ∑' q, ∫ y in vecDomain ℚ ι, F q y ∂vecMeasure ℚ ι := by
  have : IsFiniteMeasure ((vecMeasure ℚ ι).restrict (vecDomain ℚ ι)) := ⟨by
    rw [Measure.restrict_apply_univ, FourierWhittaker.vecMeasure_vecDomain]; exact ENNReal.one_lt_top⟩
  have hint : ∀ q, Integrable (F q) ((vecMeasure ℚ ι).restrict (vecDomain ℚ ι)) := fun q =>
    Integrable.mono' (integrable_const (b q)) (hc q).aestronglyMeasurable
      ((ae_restrict_iff' FourierWhittaker.measurableSet_vecDomain).2 (ae_of_all _ (hle q)))
  have hnorm : ∀ q, ∫ y in vecDomain ℚ ι, ‖F q y‖ ∂vecMeasure ℚ ι ≤ b q := by
    intro q
    calc ∫ y in vecDomain ℚ ι, ‖F q y‖ ∂vecMeasure ℚ ι
        ≤ ∫ _ in vecDomain ℚ ι, b q ∂vecMeasure ℚ ι :=
          setIntegral_mono_on (hint q).norm (integrable_const _)
            FourierWhittaker.measurableSet_vecDomain (hle q)
      _ = b q := by
          rw [setIntegral_const, measureReal_def, FourierWhittaker.vecMeasure_vecDomain,
            ENNReal.toReal_one, one_smul]
  exact (integral_tsum_of_summable_integral_norm hint
    (Summable.of_nonneg_of_le (fun q => integral_nonneg fun _ => norm_nonneg _) hnorm hb)).symm
end Ad3.GA.unipotentTranslateContinuity
