-- Prove2me | Theorems.hex_3d.hex_3c.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_pc_value
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.pc_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:08.889861+00:00
-- url     : https://prove2.me/theorems/3d3c4db4-86f6-5bfa-b33a-1cb1a5ec066b
-- title:
--   Centre piece value of a mesa slot under perturbation
-- statement:
--   **Statement (centre value of a slot).** Let $V:\mathbb N\to\mathbb R$ satisfy the piece-section gate equations `PieceHyp` (parameters $n\ge1$, $m$, $\Gamma$, section start $P$, data outputs $S_0,S_1$, height bits $abit$, perturbation $\pi$) with $|\pi_k|\le\delta$ and $(m+2)\delta\le1/1000$. Write $N=2^n-1$. Suppose:
--
--   1. $V_{S_j}=\tfrac12+G_j(U_j-\tfrac12)+C_j$ with $U_j=\tfrac38+R_j/4+c_j$, $R_j\in[0,1]$ and $|G_j|,|C_j|,|c_j|\le1/100$;
--   2. the height bits are Boolean, $V_{abit(k)}=[ab_k]$ for $k<m$, with $h=\sum_{k<m}[ab_k]2^{-(k+1)}\in[0.45,0.55]$.
--
--   Then no truncation is active and the centre-piece variable is exactly
--   $$V_{P+m+1}=\frac{G_0(2R_0-1)+G_1(2R_1-1)}{N}+h+2\Big(\tfrac4N(G_0c_0+C_0+G_1c_1+C_1)+\pi_{P-2}+\sum_{k<m}\pi_{P+k-1}\Big)+\pi_{P+m-1}.$$
--
--   This is the affine "centre" piece $a(q)+\langle g(q),x-q\rangle$ of the FGHS25 mesa, with an explicit input-independent perturbation constant.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Lemma 5.1 (p.32), construction in Sections 5.1-5.3 (p.34-44). Sub-lemma of the formalized proof of Lemma 5.1 (own decomposition of the construction).

import Mathlib
import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem pc_value (n m : ℕ) (hn : 1 ≤ n) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) (H : PieceHyp n m Γ V P S0f S1f v0 v1 bd abit π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ)
    (hδ : (m + 2) * δ ≤ 1 / 1000)
    (G0 G1 C0 C1 U0 U1 R0 R1 c0 c1 : ℝ) (ab : ℕ → Bool)
    (hG0 : |G0| ≤ 1 / 100) (hG1 : |G1| ≤ 1 / 100) (hC0 : |C0| ≤ 1 / 100) (hC1 : |C1| ≤ 1 / 100)
    (hc0 : |c0| ≤ 1 / 100) (hc1 : |c1| ≤ 1 / 100) (hR0 : 0 ≤ R0 ∧ R0 ≤ 1) (hR1 : 0 ≤ R1 ∧ R1 ≤ 1)
    (hU0 : U0 = 3 / 8 + R0 / 4 + c0) (hU1 : U1 = 3 / 8 + R1 / 4 + c1)
    (hS0 : V S0f = 1 / 2 + G0 * (U0 - 1 / 2) + C0) (hS1 : V S1f = 1 / 2 + G1 * (U1 - 1 / 2) + C1)
    (hab : ∀ k, k < m → V (abit k) = bv (ab k))
    (ha : 0.45 ≤ ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) ∧
      ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) ≤ 0.55) :
    V (P + m + 1) = G0 * (2 * R0 - 1) / (2 ^ n - 1) + G1 * (2 * R1 - 1) / (2 ^ n - 1) +
      ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) +
      (2 * (4 / (2 ^ n - 1) * (G0 * c0 + C0 + G1 * c1 + C1) + π (P - 2) +
        ∑ k ∈ Finset.range m, π (P + k - 1)) + π (P + m - 1)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
