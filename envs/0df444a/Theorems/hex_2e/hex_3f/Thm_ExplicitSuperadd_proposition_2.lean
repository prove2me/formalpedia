-- Prove2me | Theorems.hex_2e.hex_3f.Thm_ExplicitSuperadd_proposition_2
-- name    : ExplicitSuperadd.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:05.622166+00:00
-- url     : https://prove2.me/theorems/2e3fab34-6a6d-53d4-9d9c-9eb79125ee23
-- title:
--   Proposition 2 (Uniform estimate from the measurement): $\|HA(W)H\|\le\frac{C_2\gamma}{\sqrt{C_1}-\sqrt2}\|W\|_2$ for all unitaries and all $L\ge1$
-- statement:
--   Let $n,k\ge2$, let $U_1,\dots,U_k\in M_n(\mathbb C)$ be unitary, and fix $C_1>2$, $C_2>0$, $\gamma>0$ and an integer $L\ge1$. Let $\mathcal W_k=\{W=W^\dagger\in M_k: W_{II}=0,\ W_{IJ}\in\mathbb Z+i\mathbb Z,\ 0<\operatorname{Tr}(W^2)\le C_1k^2\}$, $A(W)=\sum_{I\ne J}W_{IJ}U_I^\dagger U_J$, $F=\sum_{V\in\mathcal W_k}(A(V)/(C_2k))^{2L}$ and $H=\sqrt\gamma(I_n+F)^{-1/2}$. Then every zero-diagonal Hermitian $W\in M_k(\mathbb C)$ satisfies
--
--   $$\|HA(W)H\|\le\frac{C_2\gamma}{\sqrt{C_1}-\sqrt2}\|W\|_2,\qquad(48)$$
--
--   for all $\{U_I\}_{1\le I\le k}$ and $L\ge1$.
--
--   Differences from the source:
--   - encoding: M_n, M_k (n × n and k × k complex matrices), U_1, …, U_k → matrices indexed by finite types ι, κ with n = |ι|, k = |κ|; U a family indexed by κ; reason: same objects up to relabelling the bases
--   - encoding: F = ∑_{V ∈ W_k} (A(V)/(C₂k))^{2L} → a finsum over the set W_k; reason: W_k is finite, so the finsum is the ordinary finite sum
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Proposition 2, p. 6 (PDF 11)

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix

/-- Proposition 2 (Uniform estimate from the measurement), arXiv:2609.26743v2, Supplement p. 6
(PDF 11). Let `n, k ≥ 2`, `U_1, …, U_k ∈ M_n(ℂ)` unitary, `C₁ > 2`, `C₂ > 0`, `γ > 0` and an integer
`L ≥ 1`; let `F = ∑_{V ∈ W_k} (A(V)/(C₂k))^{2L}` and `H = √γ (I_n + F)^{-1/2}`. Then every
zero-diagonal Hermitian `W ∈ M_k(ℂ)` satisfies `‖H A(W) H‖ ≤ C₂γ/(√C₁ − √2) ‖W‖₂` (48). -/
theorem proposition_2 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hn : 2 ≤ Fintype.card ι) (hk : 2 ≤ Fintype.card κ)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (C1 C2 γ : ℝ) (hC1 : 2 < C1) (hC2 : 0 < C2) (hγ : 0 < γ) (L : ℕ) (hL : 1 ≤ L)
    (W : Matrix κ κ ℂ) (hW : IsZeroDiagHerm W) :
    SuperaddPerm.opNorm (Hop γ (Fop U C1 C2 L) * opA U W * Hop γ (Fop U C1 C2 L)) ≤
      C2 * γ / (Real.sqrt C1 - Real.sqrt 2) * hsNorm W := by sorry

end ExplicitSuperadd
