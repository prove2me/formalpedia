-- Prove2me | Theorems.hex_07.hex_96.Thm_EfficientQHT_theorem_39
-- name    : EfficientQHT.theorem_39
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:27:02.136934+00:00
-- url     : https://prove2.me/theorems/0796993e-e151-5fe5-91e9-60f2e30f973b
-- title:
--   Theorem 39 · Sampling from a bounded real function
-- statement:
--   Use an offset-binary value oracle for $|f|\le1$ with $P$ input and $R$ output fractional bits. We adopt the explicit promise $\|f\|_{L^2(\gamma)}\ge1/\kappa$ used for resource estimation. This variant does not identify it with the ratio printed in Definition 36. Conditioned on a positive success flag, each probability through coordinate cutoff $D$ is within $\varepsilon$ of $\widehat f(v)^2/\|f\|_2^2$. Dividing per-attempt costs by the success probability gives $O(\kappa)$ expected queries and $\kappa n$ times a polynomial in the bit precisions and logarithms of $n,D+1,\kappa/\varepsilon$ gates. Amplification is allowed.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §5, Algorithm 4 and Theorem 39

import Mathlib
import Definitions.hex_3d.hex_7c.Def_EfficientQHT_Gaussian
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT

theorem EfficientQHT.theorem_39 :
    ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ n P R D : ℕ, 0 < n →
      ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε → ε ≤ 1/2 →
      let L := 1 + (P:ℝ) + R + Real.log n + Real.log (D+1:ℝ) + Real.log (κ/ε)
      ∃ (q m : ℕ) (U : Experiment (n*q+(R+2)) m) (out : Fin (n*q) ↪ Fin m) (flag : Fin m),
        0 < q ∧ D < 2^q ∧ (q:ℝ) ≤ C*L ∧ flag ∉ Set.range out ∧
        ∀ f : Point n → ℝ, Measurable f → cells P f →
          (∀ x, |f x| ≤ 1 ∧ ∃ z : ℤ, f x * (2:ℝ)^R = (z:ℝ)) → 1 ≤ κ^2 * energy f →
            let law := born U (valueQuery q R f)
            let s := eventProb law (fun y => y flag = true)
            0 < s ∧ (U.queryCount 0:ℝ) ≤ C*κ*s ∧ (U.gateCount:ℝ) ≤ C*κ*n*L^p*s ∧
            ∀ v : Index n, (∀ i, v i ≤ D) →
              |eventProb law (fun y => y flag = true ∧ readIndex n q out y = v) / s -
                (coeff f v)^2 / energy f| ≤ ε := by sorry
