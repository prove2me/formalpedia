-- Prove2me | Theorems.hex_1c.hex_11.Thm_UnifiedStrongConverse_theorem_2
-- name    : UnifiedStrongConverse.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:29.00548+00:00
-- url     : https://prove2.me/theorems/1c11abc3-63c4-572f-bd4d-2a07fcbfff51
-- title:
--   Theorem 2 — Ogawa–Nagaoka-type converse $\varepsilon\ge1-\exp\{-n[-sR+E_0(s,N)\{P_X,\rho_x\}]\}$ for unentangled inputs
-- statement:
--   Let $N:A'\to B$ be a channel, $n\ge1$, and consider an $(n,R,\varepsilon)$ code for classical information with $M=e^{nR}$ messages ($R=\log M/n$) and unentangled inputs (52): the code's input ensemble is the i.i.d. product of a single-letter ensemble $\{P_X(x),\rho_x\}$. Then for every $s\in[-1/2,0)$
--   $$\varepsilon\ge1-\exp\{-n[-sR+E_0(s,N)\{P_X(x),\rho_x\}]\},\qquad E_0(s,N)\{P_X,\rho_x\}=-\log\mathrm{Tr}\Big(\sum_xP_X(x)N(\rho_x)^{1/(s+1)}\Big)^{s+1}.$$
--
--   Differences from the source:
--   - reading: $e^{nR}$ messages, rate $R$ → $M\ge1$ messages (an integer), $R=\log M/n$, $e^{-nR}$ written $1/M$; reason: the message set $\{1,\dots,e^{nR}\}$ (p. 6) and $R=\log|S|/n$ (66) have an integer size
--   - reading: unentangled inputs, ensemble (52) → the code alphabet is $X_1^n$ with $P_X(x^n)=\prod_iP(x_i)$ and $\rho_{x^n}=\otimes_i\rho_{x_i}$ whenever $P_X(x^n)>0$; reason: Eq. (52) states the ensemble across the $n$ uses; signals of probability zero do not enter the code
--   - reading: (53) with $s$ from the derivation → for every $s\in[-1/2,0)$; reason: the derivation fixes $\lambda\in(1,2]$, $s=\lambda^{-1}-1\in[-1/2,0)$ (p. 8)
--   - encoding: $n\in\mathbb N$ channel uses, a nonempty message set → hypotheses $1\le n$, $1\le M$; reason: nondegeneracy conditions; the paper counts channel uses from 1 and messages from 1
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Theorem 2, p. 8, Eqs. (49), (52)-(53)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Theorem 2** (arXiv:1205.1712v3, Theorem 2, p. 8, Eq. (53)). For every `n ≥ 1` and every
`(n, R, ε)` code (`M = e^{nR}` messages, `R = log M / n`) with unentangled i.i.d. inputs (52)
built on a single-letter ensemble `{P_X, ρ_x}`, for every `s ∈ [−1/2, 0)`:
`ε ≥ 1 − exp{−n[−sR + E_0(s, N){P_X, ρ_x}]}`, with
`E_0(s, N){P_X, ρ_x} = −log Tr (Σ_x P_X(x)[N(ρ_x)]^{1/(s+1)})^{s+1}` (Eq. (49)). -/
theorem theorem_2 {a' b X₁ Y : Type} [Fintype a'] [DecidableEq a'] [Fintype b] [DecidableEq b]
    [Fintype X₁] [DecidableEq X₁] [Fintype Y] [DecidableEq Y]
    (N : MatrixMap a' b ℂ) (hN : IsCPTP N) (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (P : X₁ → ℝ) (ρ : X₁ → Matrix a' a' ℂ) (hP : IsProbVec P) (hρ : ∀ x, IsDensity (ρ x))
    (C : CQCode M (Fin n → X₁) Y (Fin n → a') (Fin n → b)) (hC : C.IsIIDEnsemble P ρ)
    (ε : ℝ) (hε : C.errorProb (tensorPow N n) ≤ ε) (s : ℝ) (hs : s ∈ Set.Ico (-1 / 2 : ℝ) 0) :
    1 - Real.exp (-(n * (-s * (Real.log M / n) + E0c s N P ρ))) ≤ ε := by sorry

end UnifiedStrongConverse
