-- Prove2me | Theorems.hex_0b.hex_c6.Thm_STOC2027BoolCSP_Approximation_lemma_7_2_score_factor_machine
-- name    : STOC2027BoolCSP.Approximation.lemma_7_2_score_factor_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:54:40.794809+00:00
-- url     : https://prove2.me/theorems/0bc6236b-2516-59a8-af50-08aa3ccbe8f6
-- title:
--   Lemma 7.2 (computational part): a machine computing the score factor
-- statement:
--   Fix $k\ge5$. There are one finite bit machine and one polynomial $P$ with the following property. Let $B$ be any rational $N\times N$ matrix that is positive semidefinite with unit diagonal, and let $0<\mu\le1$ be rational. Run the machine on the code of $B$ followed by the code of $\mu$, with an empty random tape. It halts within
--   $$P\bigl(1+L+\max(0,\lceil\log_2(1/\mu)\rceil)\bigr)$$
--   steps, where $L$ is the input length, and its output stack holds the code of the explicit rational score factor $\tilde A=s\,P_L$ (definition `STOC2027BoolCSP_Approximation_ScoreFactor`).
--
--   This is the polynomial-time computability assertion of Lemma 7.2: exact rational arithmetic on the Machin sums, the matrix powers $X^j$ ($j\le L$), the coefficients $c_j$ and the integer square root of $N4^K$.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.2, Lemma 7.2 and its proof, printed pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor

namespace STOC2027BoolCSP.Approximation

/-- Lemma 7.2, computational part (printed p. 14): for each fixed `k ≥ 5`, one finite bit machine
computes the code of the explicit rational score factor `Ã = scoreFactor k N B μ` from the code of
`B` and `μ`, deterministically, within a fixed polynomial of the input length plus `log(1/μ)`. -/
theorem lemma_7_2_score_factor_machine (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ),
      (ratToReal B).PosSemidef → (∀ i, B i i = 1) → ∀ μ : ℚ, 0 < μ → μ ≤ 1 →
        Mach.HaltsWithin (sqMatCode B ++ ratCode μ) []
          (P.eval (1 + (sqMatCode B ++ ratCode μ).length + precBits μ))
          (sqMatCode (scoreFactor k N B μ)) := by sorry

end STOC2027BoolCSP.Approximation
