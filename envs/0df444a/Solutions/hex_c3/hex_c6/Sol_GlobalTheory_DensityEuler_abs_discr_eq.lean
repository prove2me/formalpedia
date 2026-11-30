-- Prove2me | solution 1 for GlobalTheory.DensityEuler.abs_discr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:32:24.515126+00:00
-- url     : https://prove2.me/submissions/22053c0a-f1a3-4d13-8f15-f0a0f6a87655

import Mathlib
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_DensityEuler_differentIdeal_eq_top
import Theorems.hex_2c.hex_6d.Thm_GlobalTheory_rootDiscr_ge_three_halves_of_totallyComplex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.DensityEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.DensityEuler
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) :
    |(discr F : ℝ)| = (2 * Formalism.HermitianLatticesTheory.vInv E) ^ Module.finrank ℚ F := by
  obtain ⟨h1, -, -, h4⟩ := GlobalTheory.rootDiscr_ge_three_halves_of_totallyComplex E hc.cmUnram.1
  have h2 := Module.finrank_mul_finrank ℚ F E
  rw [hc.deg2] at h2
  have hf : Module.finrank ℚ F = Formalism.HermitianLatticesTheory.fDeg E := by omega
  have hd := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E)
  rw [differentIdeal_eq_top hc, Ideal.absNorm_top, one_mul, hc.deg2] at hd
  have hd' : |(discr E : ℝ)| = |(discr F : ℝ)| ^ 2 := by
    rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs, hd, Nat.cast_pow]
  rw [hf, ← h4, hd', Real.sqrt_sq (abs_nonneg _)]
end GlobalTheory.DensityEuler
