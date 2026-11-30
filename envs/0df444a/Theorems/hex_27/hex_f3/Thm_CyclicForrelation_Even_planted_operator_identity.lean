-- Prove2me | Theorems.hex_27.hex_f3.Thm_CyclicForrelation_Even_planted_operator_identity
-- name    : CyclicForrelation.Even.planted_operator_identity
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T17:08:01.576867+00:00
-- url     : https://prove2.me/theorems/27f33f20-2dff-55b6-925d-5a4ddff7522b
-- title:
--   Proof of Theorem 4, p. 11 — Construction 2 with final sign $B$ has $W=H^{\otimes n}D_BH^{\otimes n}$
-- statement:
--   Let $m\ge2$, shifts $t_1,\dots,t_{m-1}\in\mathbb F_2^n$ with $t_0=t_m=0$, sign functions $A_1,\dots,A_{m-1}$, and an arbitrary sign function $B$ on $\mathbb F_2^n$. Define
--   $$f_{2j-1}=\chi_{t_{j-1}+t_j}\ (1\le j\le m),\qquad f_{2j}=A_j\ (1\le j<m),\qquad f_{2m}(y)=B(y)\prod_{j=1}^{m-1}A_j(y+t_j).$$
--   Then the ordered cyclic product satisfies
--   $$W:=D_{f_1}H^{\otimes n}D_{f_2}H^{\otimes n}\cdots D_{f_{2m}}H^{\otimes n}=H^{\otimes n}D_BH^{\otimes n}.$$
--
--   This is the identity stated in the proof of Theorem 4 ("the same calculation as in Proposition 3 gives $W=H^{\otimes n}D_BH^{\otimes n}$"). It yields Eq. (12), $T_{2m}=N^{-1}\sum_yB(y)$, and for constant $B\equiv\sigma$ it gives Proposition 3. A direct operator proof uses $H^{\otimes n}D_{\chi_a}H^{\otimes n}=P_a$ (translation by $a$), conjugation $P_aD_AP_a=D_{A(\cdot+a)}$, and the telescoping sums $a_{j+1}+\cdots+a_m=t_j$.
--
--   **Formalization Note** Indices are zero-based: even positions $2i$ carry the character of $T_i+T_{i+1}$ with $T_0=T_m=0$ (`extendedShift`), odd positions carry $A_i$, and the last position carries `plantedFinal`. Signs are Booleans with `true` meaning $-1$, and the product is taken in the stated order with no commutations.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 2.1, Construction 2 (Eq. (8), p. 10), Proposition 3 (p. 10) and the proof of Theorem 4 (p. 11, line before Eq. (12)).

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- p. 11: for Construction 2 with the last sign replaced by an arbitrary sign function B,
the ordered product D_{f_1} H ⋯ D_{f_{2m}} H equals H D_B H. -/
theorem planted_operator_identity (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    cyclicOperator (plantedTuple t A B) = hadamard n * phaseOracle B * hadamard n := by sorry

end CyclicForrelation.Even
