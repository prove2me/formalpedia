-- Prove2me | Theorems.hex_3a.hex_e6.Thm_AgnGaussTomo_robust_iterative_seed_calibration
-- name    : AgnGaussTomo.robust_iterative_seed_calibration
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:59:57.206602+00:00
-- url     : https://prove2.me/theorems/3ae64ed8-3939-5501-9e37-9f0dcec0cc88
-- title:
--   Robust multi-round unsqueezing with a measurable final Gaussian readout
-- statement:
--   For n >= 1, kappa >= 1 and a confidence parameter delta, there is a mission Gaussian adaptive measurement scheme with K <= 5 max(1,log log kappa) calibration rounds of B = O(n^2 log(e+n+(K+1)/delta)) copies each. Its measurable index selects a final physical Gaussian readout. For a state within 1/20000 in trace distance of a Gaussian reference with covariance S >= I/(2 kappa), the final seed covariance is bounded by 2S with probability at least 1-delta. The known independent uniform coordinate can be discarded to recover the ordinary general-dyne law.
-- source:
--   Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Theorem 3.4 and Appendix A.2.2. This separates the measurable calibration and reconstruction steps and accounts explicitly for per-round confidence.

import Mathlib
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Definitions.hex_86.hex_64.Def_BosonicLearn_sequentialLaw
import Definitions.hex_94.hex_56.Def_BosonicLearn_transcriptLaw
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open MeasureTheory BosonicLearn BosonicResources Matrix
open scoped ENNReal Matrix

namespace AgnGaussTomo

theorem robust_iterative_seed_calibration
    (n : ℕ) (hn : 1 ≤ n) (κ δ : ℝ) (hκ : 1 ≤ κ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ (K B : ℕ) (Sch : AdaptiveScheme n (B*K+1) ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (idx : (Fin (B*K) → (Fin n ⊕ Fin n → ℝ) × ℝ) → ℕ)
      (seed : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (P : ℕ → FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n))),
      (K:ℝ) ≤ 5*LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/δ+20000)*20000^2 ∧
      AgnGaussTomo.IsGaussianScheme Sch ∧ Measurable idx ∧
      (∀ k, IsGaussianMeasurement (P k) (seed k)) ∧
      (∀ (σ : State (Occupation (Fin n))) x, ((Sch.povm (Fin.last (B*K)) x).law σ.coefficients).map
        (fun y => WithLp.toLp 2 y.1) = (P (idx x)).law σ.coefficients) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ), IsGaussianState π m S →
        (κ • S - (1/2:ℝ) • 1).PosSemidef → traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal (1/20000) →
        ENNReal.ofReal (1-δ) ≤ (sequentialLaw (Sch.round ρ.coefficients) (B*K) (Nat.le_succ _))
          {x | ((2:ℝ) • S - seed (idx x)).PosSemidef} := by sorry

end AgnGaussTomo
