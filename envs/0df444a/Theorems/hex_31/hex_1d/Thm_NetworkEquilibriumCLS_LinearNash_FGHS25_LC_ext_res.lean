-- Prove2me | Theorems.hex_31.hex_1d.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_ext_res
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.ext_res
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:09.443733+00:00
-- url     : https://prove2.me/theorems/311df9c3-9f1b-4dab-a8fa-4e9115821d64
-- title:
--   Robust bit extraction in the FGHS25 mesa circuit
-- statement:
--   Throughout, $C=$ `tlBuild n m Γ B` is the robust truncated-linear mesa circuit of the definition file `NetworkEquilibriumCLS_LinearNash_FGHS25TL`. For a perturbation $\pi:\mathbb N\to\mathbb R$ and input $y\in\mathbb R^2$, $V_v=$ `tv C π y v` is the value of variable $v$ when gate $k$ (variable $k+2$) is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$, with $T_{[0,1]}(t)=\max(0,\min(1,t))$ written `clip`. The circuit has four slots $\sigma\in\{0,1,2,3\}$ of length $SL$, slot $\sigma$ starting at variable $2+\sigma\,SL$; $B$ is a well-formed Boolean circuit with $w=B.n\ge1$ input wires and $n\ge1$.
--
--   **Statement (bit extraction).** Let $\delta\ge0$ with $|\pi_k|\le\delta$ for all $k$, $\delta\le 1/1000$ and $2^{n+7}\,n\,\delta\le 1/1000$. Then for every slot $\sigma<4$ there are reals $E_0,E_1$ with $|E_0|,|E_1|\le n\delta$ such that the two bit-extraction blocks of slot $\sigma$ (coordinate $0$ with parity bit $\sigma\bmod 2$, starting at variable $2+\sigma SL$, and coordinate $1$ with parity bit $\lfloor\sigma/2\rfloor$, starting at $2+\sigma SL+XL$) satisfy the extraction property `ExtRes` with errors $E_0$ and $E_1$.
--
--   Concretely, for each $i$ and every input $x$ whose decoded coordinate $Z=Z_i(x)=(N x_i-s_i+1)/2$ lies in $[0,2^{n-1}]$ (where $N=2^n-1$):
--
--   1. if all greedy comparison margins are bounded away from $0$ (`OkE`), the block reads all $n-1$ digits of $Z$ correctly, its residual equals $\tfrac14+(Z-\lfloor Z\rfloor_{\text{greedy}})/2^{n+1}+E_i$, its dirty flag lies in $[0,1]$, and the dirty flag is $0$ when all margins are at least $1/16$ (`CleanE`);
--   2. otherwise, the dirty flag is at least $3/4-2\delta$.
--
--   This is the robustness analysis of the coordinate-reading part of the FGHS25 construction: perturbations only shift the residual by a single input-independent error $E_i$, and ambiguous inputs are detected.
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

theorem ext_res (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hKδ : 2 ^ (n + 7) * (n * δ) ≤ 1 / 1000) (σ : ℕ) (hσ : σ < 4) :
    ∃ E0 E1 : ℝ, |E0| ≤ n * δ ∧ |E1| ≤ n * δ ∧
      ExtRes n 0 ((σ % 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B) δ E0 ∧
      ExtRes n 1 ((σ / 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B + XL n) δ E1 := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
