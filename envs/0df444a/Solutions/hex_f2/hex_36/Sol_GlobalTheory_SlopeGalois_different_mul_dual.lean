-- Prove2me | solution 1 for GlobalTheory.SlopeGalois.different_mul_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:39.862718+00:00
-- url     : https://prove2.me/submissions/eb5b1c2c-73be-41a5-8d42-3490b36ff0ac

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfGaloisStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix GlobalTheory.SlopeExt
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SlopeGalois
namespace GlobalTheory.SlopeGalois
theorem _root_.solution {K : Type} [Field K] [NumberField K] [DecidableEq (Free.ChooseBasisIndex ℤ (𝓞 K))]
    {δ : 𝓞 K} (hδ : δ ∈ differentIdeal ℤ (𝓞 K)) (r : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∃ α : 𝓞 K, (α : K) =
      δ * (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K) r := by
  have hdual : (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K) r ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.mem_dual (one_ne_zero (α := FractionalIdeal (𝓞 K)⁰ K))]
    intro a ha
    obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
    rw [← (RingOfIntegers.basis K).sum_repr c, map_sum, map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [map_zsmul, map_zsmul, ← integralBasis_apply, LinearMap.BilinForm.apply_dualBasis_left]
    refine zsmul_mem ?_ _
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hprod := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hδ) hdual
  rw [coeIdeal_differentIdeal ℤ ℚ,
    inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero (α := FractionalIdeal (𝓞 K)⁰ K)))] at hprod
  exact (FractionalIdeal.mem_one_iff _).mp hprod
end GlobalTheory.SlopeGalois
