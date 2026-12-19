-- Prove2me | Theorems.hex_20.hex_70.Thm_ProperEqExtensive_FX_machine
-- name    : ProperEqExtensive.FX.machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:51:43.06119+00:00
-- url     : https://prove2.me/theorems/2070e766-573b-5a70-b53f-67f8bb684ad4
-- title:
--   FIXP$_a$ reduction: polynomial-time circuit with a repeated-squaring tremble
-- statement:
--   This is the polynomial-time circuit construction for the FIXP$_a$ reduction in part (1) of Theorem 5.7.
--
--   **Claim.** For every $k\in\mathbb N$ there is a polynomial-time computable map $P$ on bit strings with the following property. Let $\Gamma$ be an extensive-form game, let $\delta>0$ be rational, and write $L=|\langle\Gamma\rangle\langle\delta\rangle|$. Then $P(\langle\Gamma\rangle\langle\delta\rangle)$ is the code $\langle N\rangle\langle C\rangle\langle\delta'\rangle$ of a FIXP$_a$ instance (Definition 2.7), where:
--
--   1. $C$ is an arithmetic circuit with $N\ge\dim\Gamma+1$ inputs and $N$ outputs mapping $[0,1]^N$ into itself;
--   2. $\delta'$ is rational with $0<\delta'\le\delta/2$;
--   3. for every fixed point $z=C(z)\in[0,1]^N$ there is an $\epsilon$ with $0<\epsilon\le 2^{-2^{L^k+k}}$ such that the profile read from coordinates $1,\dots,\dim\Gamma$ of $z$ is an $\epsilon$-sequentially proper equilibrium of $\Gamma$ in the sense of LP (4).
--
--   The intended construction appends $m=L^k+k$ squaring gates to the circuit $F$ of Lemma 5.4. These compute $\hat\epsilon=(1/2)^{2^m}$ by repeated squaring, which is allowed in FIXP$_a$ circuits (Section 2.2). The value $\hat\epsilon$ is added as output $0$, so every fixed point has coordinate $0$ equal to $\hat\epsilon$, and $F$ then sees the parameter $\hat\epsilon$.
--
--   **Formalization Note** The fixed-point profile is `Γ.unflat (Circuit.extend z)`, which reads coordinate $1+\mathrm{off}_i+\sigma$; coordinate $0$ of the circuit is the tremble parameter. The machine model is `CookPvsNP.PolyTimeComputable`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.7 (PDF p. 8), Section 2.2 repeated squaring (PDF p. 8), Lemma 5.4 (PDF p. 16), proof of Theorem 5.7(1) (PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.FX

open ProperEqExtensive

theorem machine (k : ℕ) : ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
    ∀ (Γ : EFG) (δ : ℚ), 0 < δ → ∃ (C : Circuit) (N : ℕ) (δ' : ℚ),
      P (Γ.enc ++ encRat δ) = encNat N ++ encCircuit C ++ encRat δ' ∧
      C.HasShape N N ∧ C.MapsCube N N ∧ 0 < δ' ∧ δ' ≤ δ / 2 ∧ Γ.dim + 1 ≤ N ∧
      ∀ z : Fin N → ℝ, z ∈ cube N → C.toFun N z = z →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) ∧
          Γ.IsEpsSeqProperEqFloor ε (Γ.unflat (Circuit.extend z)) := by sorry

end ProperEqExtensive.FX
