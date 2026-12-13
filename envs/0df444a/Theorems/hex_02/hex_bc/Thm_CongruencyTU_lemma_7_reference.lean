-- Prove2me | Theorems.hex_02.hex_bc.Thm_CongruencyTU_lemma_7_reference
-- name    : CongruencyTU.lemma_7_reference
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T08:33:45.93054+00:00
-- url     : https://prove2.me/theorems/02bc9fbd-e84e-563b-8402-af6804819f71
-- title:
--   Lemma 7 reference algorithm returns an elementary decomposition with bounded intermediate values
-- statement:
--   Let $T$ be a totally unimodular integer matrix with $k$ rows and $n$ columns, and let $x_0,y$ be integral solutions of $Tx\le b$. On the standard encoding of these data, the indexed tableau algorithm outputs $n$ elementary vectors $y^i$ followed by natural multiplicities $\lambda_i$. They satisfy
--   $$y-x_0=\sum_i\lambda_i y^i.$$
--   For every integral choice $0\le\mu_i\le\lambda_i$, the point $x_0+\sum_i\mu_i y^i$ is feasible.
--
--   For any nonnegative integer $R$ bounding the absolute coordinates of the initial difference, every outer residual stays within that bound. At each outer iteration the returned ray coordinates have magnitude at most one. At every outer and inner iteration all in-range tableau entries have magnitude at most one, and each row's partial dot product over the first $l$ columns has magnitude at most $lR$. These bounds apply to arbitrary iteration counts.
-- source:
--   Auxiliary formalization for Lemma 7, p. 5 of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The reference algorithm and its implementation split are specific to this Lean development.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_8f.hex_c5.Def_CongruencyTU_Lemma7Flat

open Matrix CongruencyTU CongruencyTURam.M01F

theorem CongruencyTU.lemma_7_reference {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ)
    (b : Fin k → ℤ) (x₀ y : Fin n → ℤ)
    (hT : T.IsTotallyUnimodular) (h₀ : T *ᵥ x₀ ≤ b) (hy : T *ᵥ y ≤ b) :
    let I := ([(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec x₀ ++ encVec y)
    TraceBound k n I x₀ y ∧
      ∃ (ys : Fin n → Fin n → ℤ) (lam : Fin n → ℕ),
        outF k n (initOS k n I) =
          (List.ofFn fun i => encVec (ys i)).flatten ++ List.ofFn (fun i => (lam i : ℤ)) ∧
        y - x₀ = ∑ i, (lam i : ℤ) • ys i ∧
        (∀ i, IsElementary T (ys i)) ∧
        ∀ μ : Fin n → ℕ, (∀ i, μ i ≤ lam i) → T *ᵥ (x₀ + ∑ i, (μ i : ℤ) • ys i) ≤ b := by sorry
