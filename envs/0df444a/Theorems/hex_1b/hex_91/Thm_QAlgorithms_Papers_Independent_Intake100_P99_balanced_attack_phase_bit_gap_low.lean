-- Prove2me | Theorems.hex_1b.hex_91.Thm_QAlgorithms_Papers_Independent_Intake100_P99_balanced_attack_phase_bit_gap_low
-- name    : QAlgorithms.Papers.Independent.Intake100.P99.balanced_attack_phase_bit_gap_low
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:30:24.514845+00:00
-- url     : https://prove2.me/theorems/1b9128b0-8d80-54d1-9097-dccc24949afe
-- title:
--   Balanced-attack phase/bit gap: delta <= 1/4 branch
-- statement:
--   Lemma 2 of the paper restricted to disturbance parameters
--   $\delta\in[0,1/4]$: for density matrices $\rho_n$ on $n$ Alice--Bob qubit
--   pairs together with their $n$ virtual basis coins, if the coin marginal has
--   exponentially small X-basis failure probability, then the phase/bit-gap
--   failure probability after the Bell-basis/coin-controlled Hadamard transform is
--   exponentially small for every $\varepsilon>0$. This branch has a nonempty
--   substantive parameter range (e.g. $\delta=1/8$).
-- source:
--   Gottesman--Lo--Luetkenhaus--Preskill, arXiv:quant-ph/0212066v3, PDF pp.10--11, Lemma 2, (13),(24); formalized in Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P99.

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

namespace QAlgorithms.Papers.Independent.Intake100.P99

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69 (diamond)

open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

theorem balanced_attack_phase_bit_gap_low
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2) (hlow : delta ≤ 1 / 4)
    (rho : (n : ℕ) → Matrix (PairCoinBits n) (PairCoinBits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hbalanced : ExponentiallySmall
      (fun n => coinXFailure (traceLeft (rho n)) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => phaseBitGapFailure (rho n) delta epsilon) := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P99

end
