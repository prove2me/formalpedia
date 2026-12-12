-- Prove2me | Theorems.hex_08.hex_1a.Thm_VSPSqrt_lemma_6_5
-- name    : VSPSqrt.lemma_6_5
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:42:36.775482+00:00
-- url     : https://prove2.me/theorems/081a5337-6229-5390-bf4a-d25aea56a657
-- title:
--   Lemma 6.5 — Hermite decoupling
-- statement:
--   Let $r\ge1$ and let $X_1,\dots,X_r$ be independent standard Gaussian vectors in $\mathbb R^N$, with $\bar X=r^{-1/2}\sum_iX_i$.
--
--   1. **(a), conditional expectation.** Almost surely, for every multi-index,
--   $$\mathbb E\bigl[X_1\otimes\cdots\otimes X_r\mid\bar X\bigr]=r^{-r/2}\mathrm{He}_r(\bar X).$$
--   2. **(a), moments.** For every real tensor $A$ and $q\ge1$,
--   $$\|\langle A,\mathrm{He}_r(\bar X)\rangle\|_q\le r^{r/2}\|A(X_1,\dots,X_r)\|_q .$$
--   3. **(b), conditional expectation.** Let $W_i=Y_i+iZ_i$, with all $Y_i,Z_i$ independent standard Gaussian vectors, and $\bar W=r^{-1/2}\sum_iW_i$. Almost surely,
--   $$\mathbb E[W_1\otimes\cdots\otimes W_r\mid\bar W]=r^{-r/2}\bar W^{\otimes r}.$$
--   4. **(b), moments.** For every complex tensor $A$ and $q\ge1$,
--   $$\|\langle A,\bar W^{\otimes r}\rangle\|_q\le r^{r/2}\|A(W_1,\dots,W_r)\|_q .$$
--
--   These decouple a Hermite or complex power into independent slots, so that Theorem 6.4 applies.
--
--   **Formalization Note.** In (b) the conditioning is on the pair $(\bar Y,\bar Z)$, which generates the same $\sigma$-algebra as $\bar W$. The paper states the moment bound in (b) without a range of $q$; it is formalized for $q\ge1$, as in (a).
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 6, Lemma 6.5 (a)–(b), p. 20

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_6_5 (N r : ℕ) (hr : 1 ≤ r) :
    (∀ idx : Fin r → Fin N,
      (Measure.pi fun _ : Fin r => gaussVec N)[fun X => ((∏ i, X i (idx i) : ℝ) : ℂ) |
          MeasurableSpace.comap (fun X : Fin r → Vec N => (Real.sqrt r)⁻¹ • ∑ i, X i)
            inferInstance]
        =ᵐ[Measure.pi fun _ : Fin r => gaussVec N]
          fun X => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ *
            hermiteTensor N r ((Real.sqrt r)⁻¹ • ∑ i, X i) idx) ∧
    (∀ (A : (Fin r → Fin N) → ℝ) (q : ℝ), 1 ≤ q →
      eLpNorm (fun X : Fin r → Vec N =>
          ∑ idx, (A idx : ℂ) * hermiteTensor N r ((Real.sqrt r)⁻¹ • ∑ i, X i) idx)
          (ENNReal.ofReal q) (Measure.pi fun _ : Fin r => gaussVec N) ≤
        ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
          eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i))
            (ENNReal.ofReal q) (Measure.pi fun _ : Fin r => gaussVec N)) ∧
    (∀ idx : Fin r → Fin N,
      ((Measure.pi fun _ : Fin r => gaussVec N).prod (Measure.pi fun _ : Fin r => gaussVec N))[
          fun YZ => ∏ i, ((YZ.1 i (idx i) : ℂ) + I * (YZ.2 i (idx i) : ℂ)) |
          MeasurableSpace.comap
            (fun YZ : (Fin r → Vec N) × (Fin r → Vec N) =>
              ((Real.sqrt r)⁻¹ • ∑ i, YZ.1 i, (Real.sqrt r)⁻¹ • ∑ i, YZ.2 i))
            inferInstance]
        =ᵐ[(Measure.pi fun _ : Fin r => gaussVec N).prod (Measure.pi fun _ : Fin r => gaussVec N)]
          fun YZ => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ *
            ∏ i, (((Real.sqrt r)⁻¹ • ∑ t, YZ.1 t) (idx i) +
              I * (((Real.sqrt r)⁻¹ • ∑ t, YZ.2 t) (idx i) : ℂ))) ∧
    (∀ (A : (Fin r → Fin N) → ℂ) (q : ℝ), 1 ≤ q →
      eLpNorm (fun YZ : (Fin r → Vec N) × (Fin r → Vec N) =>
          cTensorEval A ((Real.sqrt r)⁻¹ • ∑ t, YZ.1 t) ((Real.sqrt r)⁻¹ • ∑ t, YZ.2 t))
          (ENNReal.ofReal q)
          ((Measure.pi fun _ : Fin r => gaussVec N).prod (Measure.pi fun _ : Fin r => gaussVec N)) ≤
        ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
          eLpNorm (fun YZ : (Fin r → Vec N) × (Fin r → Vec N) =>
              ∑ idx, A idx * ∏ i, ((YZ.1 i (idx i) : ℂ) + I * (YZ.2 i (idx i) : ℂ)))
            (ENNReal.ofReal q)
            ((Measure.pi fun _ : Fin r => gaussVec N).prod
              (Measure.pi fun _ : Fin r => gaussVec N))) := by sorry
end VSPSqrt
