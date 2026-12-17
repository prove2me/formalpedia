-- Prove2me | Theorems.hex_19.hex_8c.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_ideal_erasure_transfer
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.ideal_erasure_transfer
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:54:51.190233+00:00
-- url     : https://prove2.me/theorems/198c74f3-f4cd-519b-8b7d-5829b1d249e1
-- title:
--   From coherent erasure probability to ideal emulator accuracy
-- statement:
--   Fix at least two normalized pure samples, an anchor, and the uniform distribution over nonanchor labels. For any density operator $\rho$ and any integer $T\ge0$, let $p_T$ be the probability of the anchor outcome after coherent erasure. Write $X$ for the ideal emulator output and $Y=U\rho U^\dagger$ for the desired output under any unitary $U$. Then
--   $$F_{\rm root}(X,Y)\ge p_T,\qquad \tfrac12\lVert X-Y\rVert_1\le\sqrt{2(1-p_T)}.$$
--   In particular $p_T\ge1$ implies $X=Y$. This specializes Theorem 3 to the reflection gates and applies the trace distance bound (B13). It requires neither generation of the sample algebra nor a support restriction on the input.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, pp. 13–16, Theorem 3 (marginal fidelity), p. 18, Eq. (B13), including the equality case of zero trace distance.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem ideal_erasure_transfer (phi : K → EuclideanSpace ℂ I) (a : K)
    (hK : 2 ≤ Fintype.card K) (hphi : ∀ k, IsState (phi k)) :
    ∀ (U : Matrix.unitaryGroup I ℂ) (rho : Matrix I I ℂ), IsDensityMatrix rho → ∀ T : ℕ,
      let pe := eraseProbability (nonanchorProbability a) (erasureGate phi a) (phi a) T rho
      let out := emulate phi a (U : Matrix I I ℂ) T rho
      let target := densityConjugation (U : Matrix I I ℂ) rho
      pe ≤ rootFidelity out target ∧
      traceDistance out target ≤ Real.sqrt (2 * (1 - pe)) ∧
      (1 ≤ pe → out = target) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
