-- Prove2me | Theorems.hex_02.hex_70.Thm_AgnGaussTomo_indexed_pure_warm_start
-- name    : AgnGaussTomo.indexed_pure_warm_start
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:58:25.866035+00:00
-- url     : https://prove2.me/theorems/0270ebe5-bc05-5e2c-9d22-32cd1c3dd754
-- title:
--   Measurable countable pure-Gaussian warm start for conditional quantum measurements
-- statement:
--   An adaptive Gaussian experiment with $K$ calibration batches and one reconstruction batch returns a measurable integer. A fixed list maps each integer to a pure Gaussian state. For contamination $o$ in trace distance and requested estimation tolerance $\eta$, the reported state is within $1801o+6750\eta$ of the input with confidence $1-\delta$ under the stated small-error conditions. Both the measurements and the fixed list are independent of the unknown state and its contamination. The countable output index can select a subsequent physical experiment.
-- source:
--   The warm-start and calibrated reconstruction proofs for Theorems 3.6 and 3.8 of Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, with an explicit classical output index.

import Mathlib
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
open MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal

namespace AgnGaussTomo
theorem indexed_pure_warm_start (n : ℕ) (hn : 1 ≤ n) (κ δ η : ℝ) (hκ : 1≤κ) (hδ : 0<δ)
    (hδ' : δ<1) (hη : 0<η) (hη' : η≤1) :
    ∃ (K B M : ℕ) (S : AdaptiveScheme n (B*K+M) ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (pick : (Fin (B*K+M) → (Fin n ⊕ Fin n → ℝ) × ℝ) → ℕ) (state : ℕ → State (Occupation (Fin n))),
      (K:ℝ) ≤ 5 * LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/(δ/2)+20000)*20000^2 ∧
      (M:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/(δ/2)+1/η)/η^2 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ Measurable pick ∧ (∀ k, state k ∈ OptGaussTomo.bosePure n) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n)) (o : ℝ),
        π ∈ OptGaussTomo.bosePure n → GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → o≤1/20000 → 4*o+15*η≤1/1800 →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (state (pick x)).coefficients ≤
          ENNReal.ofReal (1801*o+6750*η)) δ := by sorry
end AgnGaussTomo
