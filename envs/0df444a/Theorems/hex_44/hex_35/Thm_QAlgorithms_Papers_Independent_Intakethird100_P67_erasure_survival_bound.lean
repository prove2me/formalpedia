-- Prove2me | Theorems.hex_44.hex_35.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_erasure_survival_bound
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.erasure_survival_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:54:51.499055+00:00
-- url     : https://prove2.me/theorems/4435a678-263e-5f4c-93e4-b4396cb58008
-- title:
--   Spectral bound on the probability of failed coherent erasure
-- statement:
--   Let $k\ge2$ normalized pure samples generate the full algebra on their $d$-dimensional span. Fix an anchor and sample uniformly from the remaining labels. The operator norm $\lambda_\perp$ of the vectorized compressed reflection channel is strictly below one. For any supported density operator and any integer $T\ge0$, the probability $p_T$ of finding the anchor after $T$ coherent erasure steps satisfies
--   $$1-p_T\le\sqrt{d-1}\,\lambda_\perp^T.$$
--   At zero steps the power equals one. For $d\ge2$ this endpoint follows from nonnegativity of the anchor probability, while for $d=1$ the only supported density operator is the anchor.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, pp. 17–18, Eqs. (B5)–(B11a), with the zero-step case from the anchor probability definition.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem erasure_survival_bound (phi : K → EuclideanSpace ℂ I) (a : K)
    (hK : 2 ≤ Fintype.card K) (hphi : ∀ k, IsState (phi k))
    (hgen : Generates (pureSamples phi)) :
    lambdaPerp phi a < 1 ∧
    ∀ rho, IsDensityMatrix rho → InSampleSupport (pureSamples phi) rho → ∀ T : ℕ,
      1 - eraseProbability (nonanchorProbability a) (erasureGate phi a) (phi a) T rho ≤
        Real.sqrt (sampleDimension (pureSamples phi) - 1 : ℝ) * lambdaPerp phi a ^ T := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
