-- Prove2me | Theorems.hex_13.hex_05.Thm_AgnGaussTomo_calibrated_pure_reconstruction
-- name    : AgnGaussTomo.calibrated_pure_reconstruction
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:31:45.117867+00:00
-- url     : https://prove2.me/theorems/1305b0bc-d607-5ee0-8a64-e654cd7d3133
-- title:
--   Dimension-independent pure Gaussian reconstruction from a calibrated readout distribution
-- statement:
--   For each tolerance η>0 there is a decoder that always returns a pure Gaussian state, given the seed covariance W and an estimated readout probability law Q. For any pure Gaussian reference with covariance B and mean v, if 0 ≤ W ≤ 2B and Q is within total variation t of N(v,B+W), its trace distance to the decoded state is at most 450(2t+η), provided 2t+η≤1/1800. The constants are independent of the number of modes.
-- source:
--   Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, Theorem 3.6. Uses the Gaussian total variation and pure-overlap bounds from the BosonicResources mission.

import Mathlib
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
open MeasureTheory ProbabilityTheory Matrix BosonicResources BosonicLearn MarkovChainCLT
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix MatrixOrder

namespace AgnGaussTomo

theorem calibrated_pure_reconstruction (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n)),
      (∀ W Q, est W Q ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (π : State (Occupation (Fin n))) (v : Fin n ⊕ Fin n → ℝ)
        (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ),
        IsGaussianState π v B → IsPure π → W.PosSemidef → ((2:ℝ) • B-W).PosSemidef →
        0 ≤ t → 2*t+η ≤ 1/1800 →
        tvDist (Q : Measure _) (multivariateGaussian (WithLp.toLp 2 v) (B+W)) ≤ t →
        traceDist π.coefficients (est W Q).coefficients ≤ ENNReal.ofReal (450*(2*t+η)) := by sorry

end AgnGaussTomo
