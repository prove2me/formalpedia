-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds.lemmaCValRam_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:49:07.069484+00:00
-- url     : https://prove2.me/submissions/451b687f-f479-4713-81f0-c80d7135522e

import Definitions.hex_89.hex_a5.Def_Formalism_EisensteinCokernelLengths_RationalTailBound
import Definitions.hex_74.hex_3f.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_GaussRam
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f8.hex_df.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LemmaCRam
import Theorems.hex_53.hex_2a.Thm_Formalism_ZetaNonvanishing_EisensteinGaussValuationBounds_cvr_step
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
open scoped ENNReal
open Formalism.NOK
namespace Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
theorem _root_.solution : LemmaCValRam := by
  intro O _ _ _ ϖ hϖ e he ℓ hℓ E u hEis hu ell g a b₀ b₁ s₀ s₁ k hs h1 h2 hmem
  have hℓ0 : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have he0 : (1:ℝ) ≤ e := by exact_mod_cast he
  have hA0 : (0:ℝ) ≤ (a : ℝ) + 2 * e * g * ell := by positivity
  have hc0 : (0:ℝ) ≤ (b₀ : ℝ) / ℓ := div_nonneg (Nat.cast_nonneg _) hℓ0.le
  have h2r : (2:ℝ) * b₀ ≤ ℓ * b₁ := by exact_mod_cast h2
  have h2' : 2 * ((b₀ : ℝ) / ℓ) ≤ b₁ := by
    rw [← mul_div_assoc, div_le_iff₀ hℓ0]; linarith
  have hb1 : (0:ℝ) < b₁ := by
    rcases Nat.eq_zero_or_pos b₁ with hb | hb
    · subst hb
      simp only [Nat.cast_zero, mul_zero] at h1
      linarith
    · exact_mod_cast hb
  have hD0 : (0:ℝ) < (b₁:ℝ) - b₀ / ℓ := by linarith
  have hAD : ((a : ℝ) + 2 * e * g * ell) / ((b₁:ℝ) - b₀ / ℓ) < e := by
    rw [div_lt_iff₀ hD0]
    nlinarith [mul_le_mul_of_nonneg_left (show (b₁:ℝ) ≤ 2 * ((b₁:ℝ) - b₀ / ℓ) by linarith)
      (by linarith : (0:ℝ) ≤ e)]
  have key : ∀ τ : ℝ, ((a : ℝ) + 2 * e * g * ell) / ((b₁:ℝ) - b₀ / ℓ) < τ → τ ≤ e →
      (k : ℝ) ≤ (a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ := by
    intro τ hτ hτe
    have hτ0 : 0 < τ := lt_of_le_of_lt (div_nonneg hA0 hD0.le) hτ
    rw [div_lt_iff₀ hD0] at hτ
    exact cvr_step hϖ he hℓ E u hEis hu hs hmem hτ0 hτe (by nlinarith)
  generalize (a : ℝ) + 2 * e * g * ell = A at hA0 h1 hAD key ⊢
  generalize (b₀ : ℝ) / ℓ = c at hc0 h2' hD0 hAD key ⊢
  generalize (b₁ : ℝ) = B at h1 h2' hb1 hD0 hAD key ⊢
  have hmain : (k : ℝ) ≤ A + c * (A / (B - c)) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min ((e:ℝ) - A / (B - c)) (ε / (c + 1)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδdef]; exact lt_min (by linarith) (div_pos hε (by linarith))
    have hδ1 : δ ≤ (e:ℝ) - A / (B - c) := by rw [hδdef]; exact min_le_left _ _
    have hδ2 : δ ≤ ε / (c + 1) := by rw [hδdef]; exact min_le_right _ _
    have hk := key (A / (B - c) + δ) (by linarith) (by linarith)
    have hcδ : c * δ ≤ ε := by
      calc c * δ ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hδ2 hc0
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  have hD : A + c * (A / (B - c)) = A * B / (B - c) := by
    have hne : B - c ≠ 0 := hD0.ne'
    first
    | (field_simp; ring)
    | field_simp
  refine ⟨hmain.trans hD.le, (hmain.trans hD.le).trans ?_⟩
  rw [div_le_iff₀ hD0]
  nlinarith [mul_le_mul_of_nonneg_left h2' hA0]
end Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
