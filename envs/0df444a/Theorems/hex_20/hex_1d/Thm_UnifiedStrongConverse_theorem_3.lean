-- Prove2me | Theorems.hex_20.hex_1d.Thm_UnifiedStrongConverse_theorem_3
-- name    : UnifiedStrongConverse.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:11.999911+00:00
-- url     : https://prove2.me/theorems/201daa00-1481-5f2d-a51d-af076ba5d679
-- title:
--   Theorem 3 — Wolfowitz-like converse $\varepsilon\ge1-4V/(n[R-C^{(1)}]^2)-e^{-n[R-C^{(1)}]/2}$ for unentangled inputs
-- statement:
--   Let $N:A'\to B$ be a channel, $n\ge1$, and consider an $(n,R,\varepsilon)$ code for classical information with $M=e^{nR}$ messages ($R=\log M/n$) and unentangled inputs (52) built on a single-letter ensemble $\{P,\rho_x\}$. Let $C^{(1)}(N)$ be the supremum of the Holevo quantities $I(M;B)$ over all finite input ensembles (55). If $R>C^{(1)}(N)$, then
--   $$\varepsilon\ge1-\frac{4V}{n[R-C^{(1)}(N)]^2}-e^{-n[R-C^{(1)}(N)]/2},$$
--   where $V=\mathrm{Tr}\,\rho^{MB}[\log\rho^{MB}-\log(\rho^M\otimes\rho^B)]^2-[I(M;B)_\rho]^2$ is the information variance of the single-letter cq state $\rho^{MB}=\sum_xP(x)|x\rangle\langle x|\otimes N(\rho_x)$ (so $V\le A_1^{(c)}$).
--
--   Differences from the source:
--   - generalization: $A^{(c)}_1$ (62), the maximum of the information variance over all input ensembles → $V$, the information variance of the code's own single-letter ensemble; reason: $V\le A^{(c)}_1$, so the bound implies the printed one; avoids a supremum over unbounded alphabets
--   - encoding: $C^{(1)}(N)=\max I(M;B)$ (55) → a real $C_1$ with `IsLUB` of the set of Holevo quantities over all finite ensembles; reason: no real `sSup` junk value; the set is bounded by $\log|B|$, so the hypothesis is satisfiable
--   - reading: Theorem 3 as printed (no rate premise) → premise $R>C^{(1)}(N)$; reason: the section assumes "$R>C^{(1)}(N)$" (p. 9) and uses $\delta=[R-C^{(1)}]/2>0$ (p. 10)
--   - reading: unentangled inputs, ensemble (52) → the code alphabet is $X_1^n$ with $P_X(x^n)=\prod_iP(x_i)$ and $\rho_{x^n}=\otimes_i\rho_{x_i}$ whenever $P_X(x^n)>0$; reason: Eq. (52)
--   - reading: $e^{nR}$ messages, rate $R$ → $M\ge1$ messages (an integer), $R=\log M/n$, $e^{-nR}$ written $1/M$; reason: the message set $\{1,\dots,e^{nR}\}$ (p. 6) and $R=\log|S|/n$ (66) have an integer size
--   - encoding: $n\in\mathbb N$ channel uses, a nonempty message set → hypotheses $1\le n$, $1\le M$; reason: nondegeneracy conditions; the paper counts channel uses from 1 and messages from 1
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Theorem 3, p. 10, Eqs. (62)-(65)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Theorem 3** (arXiv:1205.1712v3, Theorem 3, p. 10, Eq. (65)): Wolfowitz-like converse.
For every `n ≥ 1` and every `(n, R, ε)` code (`M = e^{nR}` messages, `R = log M / n`) with
unentangled i.i.d. inputs (52) built on a single-letter ensemble `{P, ρ_x}`, if `R > C^(1)(N)`
then `ε ≥ 1 − 4V/(n[R − C^(1)(N)]^2) − e^{−n[R − C^(1)(N)]/2}`, where `C^(1)(N)` is the supremum
of the Holevo quantities (55) and `V` is the information variance (62) of the single-letter cq
state `Σ_x P(x)|x⟩⟨x| ⊗ N(ρ_x)` (so `V ≤ A_1^(c)`). -/
theorem theorem_3 {a' b X₁ Y : Type} [Fintype a'] [DecidableEq a'] [Fintype b] [DecidableEq b]
    [Fintype X₁] [DecidableEq X₁] [Fintype Y] [DecidableEq Y]
    (N : MatrixMap a' b ℂ) (hN : IsCPTP N) (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (P : X₁ → ℝ) (ρ : X₁ → Matrix a' a' ℂ) (hP : IsProbVec P) (hρ : ∀ x, IsDensity (ρ x))
    (C : CQCode M (Fin n → X₁) Y (Fin n → a') (Fin n → b)) (hC : C.IsIIDEnsemble P ρ)
    (ε : ℝ) (hε : C.errorProb (tensorPow N n) ≤ ε)
    (C1 : ℝ) (hC1 : IsLUB (holevoSet N) C1) (hR : C1 < Real.log M / n) :
    1 - 4 * mutualVar (cqState P (fun x => N (ρ x))) / (n * (Real.log M / n - C1) ^ 2)
      - Real.exp (-(n * (Real.log M / n - C1) / 2)) ≤ ε := by sorry

end UnifiedStrongConverse
