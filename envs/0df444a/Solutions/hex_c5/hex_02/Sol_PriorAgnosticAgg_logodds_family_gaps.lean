-- Prove2me | solution 1 for PriorAgnosticAgg.logodds_family_gaps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:27:10.350905+00:00
-- url     : https://prove2.me/submissions/fbd17794-184a-48f9-8529-7a8fe70c5b98

import Mathlib
import Theorems.hex_1e.hex_56.Thm_PriorAgnosticAgg_RegCI_fAlpha_family_sharp_ge
import Theorems.hex_83.hex_46.Thm_PriorAgnosticAgg_RegCI_known01_fAlpha_family_ge
import Theorems.hex_68.hex_35.Thm_PriorAgnosticAgg_RegM_fAlphaGamma_family_ge

universe u

namespace PriorAgnosticAgg

lemma sqrt5_le : Real.sqrt 5 ≤ 2236068 / 1000000 := by
  have h0 := Real.sqrt_nonneg 5
  have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith [sq_nonneg (Real.sqrt 5 - 2236068 / 1000000)]

theorem logodds_family_gaps :
    (((5 * Real.sqrt 5 - 11) / 8 + 47 / 1000000 : ℝ) : EReal) ≤
        ⨅ α ∈ Set.Icc (0:ℝ) 1, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((31 / 1326 + 21 / 10000 : ℝ) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) ∧
    (((5 * Real.sqrt 5 - 11) / 8 + 21 / 100000 : ℝ) : EReal) ≤
        ⨅ α ∈ Set.Icc (0:ℝ) 1, ⨅ γ : ℝ,
          RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by
  have hs := sqrt5_le
  refine ⟨le_trans (EReal.coe_le_coe_iff.mpr ?_) RegCI_known01_fAlpha_family_ge,
    le_trans (EReal.coe_le_coe_iff.mpr ?_) RegCI_fAlpha_family_sharp_ge,
    le_trans (EReal.coe_le_coe_iff.mpr ?_) RegM_fAlphaGamma_family_ge⟩
  · linarith
  · norm_num
  · linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((5 * Real.sqrt 5 - 11) / 8 + 47 / 1000000 : ℝ) : EReal) ≤
        ⨅ α ∈ Set.Icc (0:ℝ) 1, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((31 / 1326 + 21 / 10000 : ℝ) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) ∧
    (((5 * Real.sqrt 5 - 11) / 8 + 21 / 100000 : ℝ) : EReal) ≤
        ⨅ α ∈ Set.Icc (0:ℝ) 1, ⨅ γ : ℝ,
          RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI :=
  PriorAgnosticAgg.logodds_family_gaps
