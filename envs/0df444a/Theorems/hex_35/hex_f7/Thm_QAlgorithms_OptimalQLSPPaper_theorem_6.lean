-- Prove2me | Theorems.hex_35.hex_f7.Thm_QAlgorithms_OptimalQLSPPaper_theorem_6
-- name    : QAlgorithms.OptimalQLSPPaper.theorem_6
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:26.083492+00:00
-- url     : https://prove2.me/theorems/35f7fd53-87f1-5bc1-ad95-6c448d3bdd7c
-- title:
--   Theorem 6 — QLSP from a block encoding [CAS⁺22, Thm. 11] (cited)
-- statement:
--   Given an exact block encoding of an invertible $n\times n$ matrix $M$ with $\|M\|\le1$, $\|M^{-1}\|\le\kappa$, and a state-preparation oracle for $|b\rangle$, a fixed query program outputs a heralded solution (success probability $\ge1/2$, conditional trace distance $\le\epsilon$) using $O(\kappa\log(2/\epsilon))$ queries to the two oracles.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Theorem 6 (citing Costa et al., Theorem 11).
--
--   **Differences from the source.** Cited result, used as a black box by the paper; it should be discharged from the Costa et al. mission. $\log(2/\epsilon)$ replaces $\log(1/\epsilon)$ so the bound is meaningful for all $\epsilon<1$.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem theorem_6 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a w : ℕ) (hn : 0 < n) (kappa eps : ℝ), 1 ≤ kappa → 0 < eps → eps < 1 →
      ∃ (I work : ℕ) (layout : Fin I ≃ Fin n × Fin work) (start : EuclideanSpace ℂ (Fin I))
        (_ : IsState start)
        (P : RetainedOracle.QueryProgram (BlockQLSPRegs a n w) (fun _ => true) (Fin I)),
        ∀ (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M), specNorm M ≤ 1 → specNorm M⁻¹ ≤ kappa →
        ∀ (bvec : EuclideanSpace ℂ (Fin n)) (hb : bvec ≠ 0)
          (O : (k : Fin 2) → Matrix (BlockQLSPRegs a n w k) (BlockQLSPRegs a n w k) ℂ),
          IsBlockEncoding (zeroAnc a) (O 0) 1 0 M →
          LinearSystemAccess.IsWorkspaceStatePrep bvec (O 1) →
            OptimalQLSP.IsTraceHeraldedSolution hn M hM bvec hb
              (RetainedOracle.retainedOutput layout P O (pureDensity start) true)
              (RetainedOracle.retainedOutput layout P O (pureDensity start) false) eps ∧
            (RetainedOracle.worstCaseQueries P O (fun _ => 1) (pureDensity start) : ℝ) ≤
              C * kappa * Real.log (2 / eps) := by
  sorry

end QAlgorithms.OptimalQLSPPaper
