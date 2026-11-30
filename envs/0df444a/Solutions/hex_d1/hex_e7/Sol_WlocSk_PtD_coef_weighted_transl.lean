-- Prove2me | solution 1 for WlocSk.PtD.coef_weighted_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:40:16.242051+00:00
-- url     : https://prove2.me/submissions/449eead8-1fc5-49ee-8a13-cca2e96ef60c

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Theorems.hex_64.hex_9e.Thm_WlocSk_PtD_opn_nonneg
import Theorems.hex_4b.hex_01.Thm_WlocSk_PtD_opn_mul
import Theorems.hex_f8.hex_e4.Thm_WlocSk_PtD_nilradical_half_sum_nonneg
import Theorems.hex_69.hex_93.Thm_WlocSk_PtD_lint_lmul
import Theorems.hex_69.hex_35.Thm_WlocSk_PtD_ae_gr
import Theorems.hex_9f.hex_ed.Thm_WlocSk_PtD_inner_iso
import Theorems.hex_ec.hex_06.Thm_WlocSk_PtD_sigma_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
attribute [local instance] WlocSk.PtD.instAlgCLM
attribute [local instance] WlocSk.PtD.instModCLM
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)}
namespace WlocSk.PtD
theorem _root_.solution (hσ : IsURepOn (Gr k r) σ) {μ : Measure (Mt k r)}
    (hconc : μ {x | Matrix.of x ∉ Gr k r} = 0) (hinv : ∀ s ∈ Gr k r, μ.map (lmulM s) = μ)
    (w : H) {x₀ : Mat k r} (hx₀ : x₀ ∈ Gr k r) :
    ∫⁻ g, ‖⟪σ x₀ w, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μ ≤
      ENNReal.ofReal (opn x₀ ^ N1H k r) *
        ∫⁻ g, ‖⟪w, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μ := by
  rw [← lint_lmul hx₀ (hinv x₀ hx₀), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_gr hconc] with g hg
  show ‖⟪σ x₀ w, σ (x₀ * Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (x₀ * Matrix.of g) ^ N1H k r) ≤
    ENNReal.ofReal (opn x₀ ^ N1H k r) *
      (‖⟪w, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r))
  rw [sigma_mul hσ hx₀ hg, inner_iso hσ hx₀]
  have h1 : opn (x₀ * Matrix.of g) ^ N1H k r ≤ opn x₀ ^ N1H k r * opn (Matrix.of g) ^ N1H k r := by
    rw [← Real.mul_rpow (opn_nonneg _) (opn_nonneg _)]
    exact Real.rpow_le_rpow (opn_nonneg _) (opn_mul _ _) nilradical_half_sum_nonneg
  calc ‖⟪w, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (x₀ * Matrix.of g) ^ N1H k r)
      ≤ ‖⟪w, σ (Matrix.of g) w⟫_ℂ‖ₑ *
          (ENNReal.ofReal (opn x₀ ^ N1H k r) * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r)) := by
        gcongr
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (opn_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal h1
    _ = _ := by ring
end WlocSk.PtD
