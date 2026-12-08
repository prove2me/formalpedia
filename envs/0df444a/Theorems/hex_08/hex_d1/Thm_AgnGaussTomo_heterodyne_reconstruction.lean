-- Prove2me | Theorems.hex_08.hex_d1.Thm_AgnGaussTomo_heterodyne_reconstruction
-- name    : AgnGaussTomo.heterodyne_reconstruction
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:06:24.267553+00:00
-- url     : https://prove2.me/theorems/08d1e149-dc00-50ed-a947-5deddb8f0b97
-- title:
--   Deterministic reconstruction from robust heterodyne moments (Theorem 3.2, Appendix A.2.1)
-- statement:
--   For n ≥ 1, fix a relative error tolerance 0 ≤ ζ ≤ 1/4. There is a single decoder from a candidate heterodyne mean and covariance to a Gaussian state. Suppose a state ρ is within trace distance ζ of a Gaussian state π with mean m and covariance V. Write C = (V+I)/2. If the estimated mean and symmetric covariance satisfy the two whitened errors of equation (14) with tolerance ζ, the decoder output is simultaneously within 100(n + tr(V⁻¹))ζ and 100 E(m,V)ζ in trace distance of ρ. The decoder first inflates the estimate as in equation (93). It returns a fixed Gaussian on unrealizable inputs. The bounds include the distance between ρ and π.
-- source:
--   Arulandu, Chen, Chen, Li, Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810 (mission version of 3 Nov 2026), Theorem 3.2 and Appendix A.2.1, Eqs. (14), (17), (93), printed pp. 13–15, 69 (PDF pp. 16–18, 72). Deterministic reconstruction step, with explicit universal constants.

import Mathlib
import Definitions.hex_4a.hex_70.Def_AgnGaussTomo_energy
import Definitions.hex_5c.hex_fe.Def_AgnGaussTomo_frobNorm
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
open Matrix
open scoped Matrix ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open BosonicLearn GaussEITomo

namespace AgnGaussTomo

theorem heterodyne_reconstruction : ∀ n : ℕ, 1 ≤ n → ∀ ζ : ℝ, 0 ≤ ζ → ζ ≤ 1/4 →
    ∃ decode : (InterleavedQuadrature (Fin n) → ℝ) → OscillatorCovariance (Fin n) →
      State (Occupation (Fin n)),
    (∀ μ U, decode μ U ∈ OptGaussTomo.boseGauss n) ∧
    ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)) (μ : InterleavedQuadrature (Fin n) → ℝ)
      (U : OscillatorCovariance (Fin n)),
      GaussianAt π.coefficients m V →
      traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal ζ →
      U.transpose = U →
      vnorm2 (invSqrt ((1/2:ℝ) • (V+1)) *ᵥ (μ-m)) ≤ ζ →
      frobNorm (invSqrt ((1/2:ℝ) • (V+1))*U*invSqrt ((1/2:ℝ) • (V+1))-1) ≤ ζ →
      traceDist ρ.coefficients (decode μ U).coefficients ≤
        ENNReal.ofReal (100*((n:ℝ)+V⁻¹.trace)*ζ) ∧
      traceDist ρ.coefficients (decode μ U).coefficients ≤ ENNReal.ofReal (100*energy m V*ζ) := by sorry

end AgnGaussTomo
