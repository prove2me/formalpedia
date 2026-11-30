-- Prove2me | Theorems.hex_25.hex_b1.Thm_OAI_PiExponent_DeterminantContradiction_FiniteTranslation_translation_prefactor_bound
-- name    : OAI.PiExponent.DeterminantContradiction.FiniteTranslation.translation_prefactor_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-18T17:35:50.101269+00:00
-- url     : https://prove2.me/theorems/25b13752-f7e0-41dc-8a97-4ff2031cfdea
-- title:
--   Binomial prefactor and logarithmic-tail coefficient estimate
-- statement:
--   For every admissible row and choice, the norm of the binomial prefactor multiplied by the selected logarithmic-tail coefficient is bounded by the stated exponential in H.
-- source:
--   https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PiExponent/Analysis/Collision.lean, formal_period_collision_bound; https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PiExponent/Analysis/DeterminantAnalyticBound.lean, translated_summand_bound and log_norm_sum_le; https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PiExponent/Analysis/TranslationCountLimit.lean, translationTermCount. Synthesized explicit actual-matrix bridge obligation for Approximation/DeterminantContradiction.lean, AnalyticAggregateStatement; not claimed to be proved by those source lemmas.

import Definitions.hex_2f.hex_f4.Def_OAI_PiExponent_FiniteActualTranslation

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open OAI.PiExponent.DeterminantContradiction.FiniteTranslation

theorem OAI.PiExponent.DeterminantContradiction.FiniteTranslation.translation_prefactor_bound
    {nu : ℝ} (d : FixedData nu) (hnu : 0 ≤ nu) {H : ℝ}
    (hH : 0 < H) (r : Row d H) (t : Choice d H r) :
    ‖(((∏ i : Fin d.m,
          (t.1.1 i).choose (r.2.1 i.succ) *
            (t.1.1 i - r.2.1 i.succ).choose (t.2.1 i) : ℕ) : ℂ) *
      PowerSeries.coeff (t.2.2 : ℕ)
        (∏ i : Fin d.m,
          ((PowerSeries.trunc
            (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i)
            (PowerSeries.log ℂ) : PowerSeries ℂ) - PowerSeries.log ℂ) ^
              (t.2.1 i : ℕ)))‖ ≤
      Real.exp (H * (Real.log 4 / d.wstar + Real.log 2 / (d.v0 : ℝ))) := by sorry
