-- Prove2me | solution 1 for GlobalTheory.BesselPeriodNonzero.inner_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:26:30.694979+00:00
-- url     : https://prove2.me/submissions/223f7ac2-4ef3-42b9-8124-3d177390a295

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselQuotientMassEqConstMulNormSqTranslatesStatement
import Definitions.hex_2e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKFinNeZeroOfCwCont
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapDimensionFormula
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNonneg
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_f3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrable
import Definitions.hex_e5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayThresholdsOfSpectralGapCondition
import Definitions.hex_1f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecSmoothAtGapOfDecSmooth
import Definitions.hex_2b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesBesselGap
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselPeriodNonzero
open Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.BesselPeriodNonzero
namespace _root_.GlobalTheory.BesselPeriodNonzero
theorem _root_.solution {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ν : Measure X}
    {f g : X → E} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (h1 : Integrable (fun x => ‖f x‖ ^ 2) ν) (h2 : Integrable (fun x => ‖g x‖ ^ 2) ν) :
    Integrable (fun x => ⟪f x, g x⟫_ℂ) ν ∧
      ∫ x, ‖⟪f x, g x⟫_ℂ‖ ∂ν ≤ ∫ x, ‖f x‖ ^ 2 ∂ν + ∫ x, ‖g x‖ ^ 2 ∂ν ∧
      2 * (∫ x, ⟪f x, g x⟫_ℂ ∂ν).re = ∫ x, ‖f x + g x‖ ^ 2 ∂ν - ∫ x, ‖f x‖ ^ 2 ∂ν - ∫ x, ‖g x‖ ^ 2 ∂ν := by
  have hb : ∀ x, ‖⟪f x, g x⟫_ℂ‖ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2 := by
    intro x
    have := norm_inner_le_norm (𝕜 := ℂ) (f x) (g x)
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg (g x)]
  have hint : Integrable (fun x => ⟪f x, g x⟫_ℂ) ν :=
    Integrable.mono' (h1.add h2) (hf.inner hg) (ae_of_all _ hb)
  refine ⟨hint, ?_, ?_⟩
  · rw [← integral_add h1 h2]
    exact integral_mono hint.norm (h1.add h2) hb
  · have e : (fun x => ‖f x + g x‖ ^ 2) = fun x => ‖f x‖ ^ 2 + 2 * (⟪f x, g x⟫_ℂ).re + ‖g x‖ ^ 2 :=
      funext fun x => norm_add_sq (𝕜 := ℂ) (f x) (g x)
    have hre : Integrable (fun x => 2 * (⟪f x, g x⟫_ℂ).re) ν := hint.re.const_mul 2
    have hre' : ∫ x, (⟪f x, g x⟫_ℂ).re ∂ν = (∫ x, ⟪f x, g x⟫_ℂ ∂ν).re := integral_re hint
    have s1 : ∫ x, (‖f x‖ ^ 2 + 2 * (⟪f x, g x⟫_ℂ).re + ‖g x‖ ^ 2) ∂ν =
        ∫ x, (‖f x‖ ^ 2 + 2 * (⟪f x, g x⟫_ℂ).re) ∂ν + ∫ x, ‖g x‖ ^ 2 ∂ν := integral_add (h1.add hre) h2
    have s2 : ∫ x, (‖f x‖ ^ 2 + 2 * (⟪f x, g x⟫_ℂ).re) ∂ν =
        ∫ x, ‖f x‖ ^ 2 ∂ν + ∫ x, 2 * (⟪f x, g x⟫_ℂ).re ∂ν := integral_add h1 hre
    rw [e, s1, s2, integral_const_mul, hre']
    ring
end _root_.GlobalTheory.BesselPeriodNonzero
end GlobalTheory.BesselPeriodNonzero
