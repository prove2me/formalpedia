-- Prove2me | Theorems.hex_2e.hex_87.Thm_ChoresWMMS_wmms_ptas_polytime
-- name    : ChoresWMMS.wmms_ptas_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:22:39.136962+00:00
-- url     : https://prove2.me/theorems/2e87b74f-623e-52b7-8952-33ad490dafd6
-- title:
--   Polytime $(1+\delta)$-approximation of all $\mathrm{WMMS}_i$ (PTAS of [21], App. A.2)
-- statement:
--   A polynomial-time approximation scheme for the WMMS values (Appendix A.2 of the mission paper, via Hochbaum–Shmoys [21]), in the encoding of `ChoresWMMS_Complexity`.
--
--   Fix $\delta>0$. There is a function $P$ on bit strings, polynomial-time computable on Cook's one-tape Turing machine, such that for every valid rational instance $I$ with agents $1,\dots,n$ and every rational $\alpha$:
--   $$
--   P\big(\langle I\rangle\langle\alpha\rangle\big)=\langle I\rangle\langle\alpha\rangle\langle\mu_1\rangle\cdots\langle\mu_n\rangle
--   $$
--   for some rationals $\mu_i$ with
--   $$
--   \mathrm{WMMS}_i\ \le\ \mu_i\ \le\ (1+\delta)\,\mathrm{WMMS}_i\qquad(i=1,\dots,n).
--   $$
--
--   As Appendix A.2 explains, $\mathrm{WMMS}_i/w_i$ is the minimum makespan of scheduling jobs of sizes $v_i(e)$ on machines of speeds $w_1,\dots,w_n$. The dual-approximation PTAS of Hochbaum and Shmoys computes a $(1+\delta)$-approximation in time polynomial for fixed $\delta$. The value $\alpha$ is only copied; it is part of the input so that the output can feed the next stage of Theorem 2's algorithm.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable` on `List Bool`; the codes are the self-delimiting `encRat` codes.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30): 'this problem possesses a polynomial-time approximation scheme (PTAS) [21] ... one can find, in polynomial time, an (1+eps)-approximation of the minimum makespan, which equals an (1+eps)-approximation of WMMS_i'; [21] Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem wmms_ptas_polytime (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
      ∀ (I : RatInstance) (α : ℚ), I.toInstance.Valid →
        ∃ μ : Fin (I.nPred + 1) → ℚ,
          P (I.code ++ encRat α) =
            I.code ++ encRat α ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (μ i)) ∧
          ∀ i, WMMS I.toInstance i ≤ μ i ∧ (μ i : ℝ) ≤ (1 + δ) * WMMS I.toInstance i := by sorry

end ChoresWMMS
