-- Prove2me | Theorems.hex_39.hex_05.Thm_GlobalTheory_LatticeCount_tsum_one_add_norm_rpow_neg_le
-- name    : GlobalTheory.LatticeCount.tsum_one_add_norm_rpow_neg_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:48.487588+00:00
-- url     : https://prove2.me/theorems/3905c7c3-bf97-4dab-952b-44c5b879bca8
-- title:
--   Lattice Count: tsum one add norm rpow neg le
-- statement:
--   The Lattice Count construction uses the tsum one add norm rpow neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L104-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L104-L165

import Mathlib
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
open GlobalTheory GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.LatticeCount.tsum_one_add_norm_rpow_neg_le (hD : 1 ≤ finrank ℝ V) {M : ℝ}
    (hM : (finrank ℝ V : ℝ) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : AddSubgroup V) (r : ℝ), 0 < r → (∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) →
      Summable (fun x : ((Λ : Set V) \ {0} : Set V) => (1 + ‖(x : V)‖) ^ (-M)) ∧
      ∑' x : ((Λ : Set V) \ {0} : Set V), (1 + ‖(x : V)‖) ^ (-M) ≤
        C * (r ^ (-(finrank ℝ V : ℝ)) + 1) * (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by sorry
