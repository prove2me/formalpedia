-- Prove2me | Theorems.hex_40.hex_53.Thm_QAlgorithms_Papers_Independent_Intake100_P99_complementary_coin_concentration_high
-- name    : QAlgorithms.Papers.Independent.Intake100.P99.complementary_coin_concentration_high
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:18:22.205482+00:00
-- url     : https://prove2.me/theorems/40530078-3841-55c9-9eb3-470035ef14bd
-- title:
--   Complementary coin concentration: delta > 1/4 branch
-- statement:
--   Lemma 1 of the paper restricted to disturbance parameters
--   $\delta\in(1/4,1/2]$: for density matrices $\rho_n$ on $n$ qubits, if the
--   X-basis failure probability is exponentially small then the Z-basis tail at
--   every $\varepsilon>0$ is exponentially small.
-- source:
--   Gottesman--Lo--Luetkenhaus--Preskill, arXiv:quant-ph/0212066v3, PDF p.11, Lemma 1 and (19)--(20); formalized in Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P99.

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

namespace QAlgorithms.Papers.Independent.Intake100.P99

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69 (diamond)

open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

theorem complementary_coin_concentration_high
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2) (hhigh : 1 / 4 < delta)
    (rho : (n : ℕ) → Matrix (Qubits n) (Qubits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hX : ExponentiallySmall (fun n => coinXFailure (rho n) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => coinZFailure (rho n) delta epsilon) := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P99

end
