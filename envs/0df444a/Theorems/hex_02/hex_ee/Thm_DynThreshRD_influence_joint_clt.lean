-- Prove2me | Theorems.hex_02.hex_ee.Thm_DynThreshRD_influence_joint_clt
-- name    : DynThreshRD.influence_joint_clt
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T23:35:02.999125+00:00
-- url     : https://prove2.me/theorems/02ee911d-9099-507e-9f09-4998c6044889
-- title:
--   Joint central limit theorem for the two unit influence functions
-- statement:
--   Under the corrected hypotheses of Theorem 5, let $\psi^R_{n,i}$ be the population influence function of Lemma C.6 evaluated on trajectory $i$. The two normalized sums satisfy
--   $$n^{-1/2}\sum_{i=1}^n(\psi^Y_{n,i},\psi^A_{n,i})\ \Rightarrow\ N_2(0,S),\qquad S=\begin{pmatrix}V_{YY}&V_{YA}\\V_{YA}&V_{AA}\end{pmatrix}.$$
--   This is the triangular-array limit used after centering the two empirical regression coefficients in Lemma C.7.
-- source:
--   Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, proof of Lemma C.7, p. 56, last displayed limit before the covariance and Lindeberg calculations.

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD
theorem influence_joint_clt (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    ConvInDistNormal2 (sampleLaw M c)
      (fun n D => 1 / Real.sqrt (n : ℝ) * ∑ i, psiN M γ c K (h n) (Tn n) .Y (D i))
      (fun n D => 1 / Real.sqrt (n : ℝ) * ∑ i, psiN M γ c K (h n) (Tn n) .A (D i))
      !![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A] := by sorry

end DynThreshRD
