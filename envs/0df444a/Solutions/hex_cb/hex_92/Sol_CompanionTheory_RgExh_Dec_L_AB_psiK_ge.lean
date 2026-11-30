-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.psiK_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:17:25.848927+00:00
-- url     : https://prove2.me/submissions/9ad10cd9-4f01-4d75-8aad-75017c3e3db6

import Definitions.hex_40.hex_f0.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_HsConjTranspose
import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (q : Matrix (Fin n) (Fin n) ℂ → ℂ) (w : ℝ) (g : S7.UJ ε) :
    ‖q (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w) ≤ PsiK ε q w (S7.toM g) := by
  unfold PsiK
  gcongr
  refine le_iSup_of_le (1 : S7.KG ε) ?_
  have : S7.toMK (1 : S7.KG ε) = 1 := rfl
  rw [this, Matrix.mul_one]
end CompanionTheory.RgExh.Dec.L.AB
