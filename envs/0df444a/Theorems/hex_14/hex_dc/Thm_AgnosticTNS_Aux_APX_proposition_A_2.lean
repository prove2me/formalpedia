-- Prove2me | Theorems.hex_14.hex_dc.Thm_AgnosticTNS_Aux_APX_proposition_A_2
-- name    : AgnosticTNS.Aux.APX.proposition_A_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:52.183921+00:00
-- url     : https://prove2.me/theorems/14dcd266-06a3-5c5b-8503-25cd99f19ad1
-- title:
--   Proposition A.2: correctness of the sequential MPS learner
-- statement:
--   This is the correctness guarantee of the sequential MPS learner.
--
--   Let $n\ge1$, $d\ge2$, $\chi\ge1$, and let $P_n$ be the path $1-2-\cdots-n$. Let $|\psi\rangle\in\mathcal S_d(P_n,\chi)$ be a normalised matrix product state of bond dimension $\chi$. Set
--   $$
--   \kappa=\max\{1,\lceil\log_d\chi\rceil\},\qquad m=\max\{n-\kappa,0\}.
--   $$
--   Algorithm 5 (LearnMPS) is the run of Algorithm 1 along the following learning sequence, with residual size $p_i=\kappa$ and retained rank $\Lambda_i=\chi$ at every step. For $n>\kappa$ there are $L=m$ steps. Step $i$ has active block
--   $$
--   M_i=\{i,i+1,\dots,i+\kappa\},
--   $$
--   so $S_i=\{1,\dots,i+\kappa\}$, $F_1=\{1,\dots,\kappa+1\}$, $F_i=\{i+\kappa\}$ for $i\ge2$, and $I_i=\{i-1\}$. At each step, qudit $i$ is projected onto $|0\rangle$ and the residual is $R_i=M_i\setminus\{i\}$. For $n\le\kappa$ there is a single non-compressing step with $S_1=F_1=[n]$; the algorithm then performs only the final tomography step. At step $i$, the cumulative postselection operation is $K_{i-1}=P_{i-1}U_{i-1}\cdots P_1U_1$. Here $\tilde U_i$ is unitary on $M_i$ and maps the span $W_i$ of the $\chi$ leading eigenvectors of the estimate $\hat\sigma_i$ into $|0\rangle_i\otimes(\mathbb C^d)^{\otimes\kappa}$. The operators are $U_i=\tilde U_i\otimes I$ and $P_i=|0\rangle\langle0|_i\otimes I$. The final estimate $\hat\tau$ is tomography of the residual $R=\{m+1,\dots,n\}$, and $|\hat\phi\rangle$ is a normalised top eigenvector of $\hat\tau$. The output is
--   $$
--   |\hat\psi\rangle=U_1^\dagger U_2^\dagger\cdots U_m^\dagger\big(|0^m\rangle\otimes|\hat\phi\rangle\big).
--   $$
--
--   **Proposition A.2.** Assume every Sub-Tomography call succeeds with trace-norm error at most $\eta$: $\|\sigma_i-\hat\sigma_i\|_1\le\eta$ at each step and $\|\tau-\hat\tau\|_1\le\eta$ for the final residual state. If
--   $$
--   0\le\eta\le\frac1{8n},
--   $$
--   then
--   $$
--   \big\||\psi\rangle\langle\psi|-|\hat\psi\rangle\langle\hat\psi|\big\|_1\le2\sqrt{2n\eta}+4\sqrt\eta .
--   $$
--
--   With $\eta=\epsilon^2/(128n)$ the right-hand side is at most $\epsilon$ for every $\epsilon\in(0,1]$. This is the accuracy statement behind the MPS sample-complexity bound (Theorem 4.9).
--
--   **Formalization Note** Vertices and steps are $0$-indexed. The learning sequence is pinned down by `hL`, `hS`, `hF` and `hI`, with $L=\max\{n-\kappa,1\}$. The run is any `Run` with `Run.IsValid (fun _ => κ) (fun _ => χ)` whose compressing steps keep $R_i=M_i\setminus\{i\}$ (`hR`). Accuracy is `Run.IsAccurate (fun _ => κ) ρ (fun _ => η) η` with $\rho=|\psi\rangle\langle\psi|$. The output is `Run.psiHat (fun _ => κ)`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.1, Algorithm 5 (LearnMPS, p.67), Proposition A.2, Eqs. (A.10)-(A.12), pp.68-69

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_76.hex_66.Def_AgnosticTNS_Run_IsAccurate
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix

namespace AgnosticTNS.Aux.APX

theorem proposition_A_2 {n d : ℕ} (hd : 2 ≤ d) (χ : ℕ) (hχ : 1 ≤ χ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d (SimpleGraph.pathGraph n) χ)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n)
    (hL : Ls.L = max (n - κ) 1)
    (hS : ∀ i, Ls.S i = Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ)
    (hF : ∀ i, Ls.F i = Finset.univ.filter fun v : Fin n =>
      if i.val = 0 then v.val ≤ κ else v.val = i.val + κ)
    (hI : ∀ i j, j ∈ Ls.I i ↔ j.val + 1 = i.val)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card →
      run.R i = (Mset Ls run.R i).filter fun v => i.val < v.val)
    (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (8 * n))
    (hacc : run.IsAccurate (fun _ => κ) (vecMulVec ψ (star ψ)) (fun _ => η) η) :
    WildeQIT.traceNorm (vecMulVec ψ (star ψ) -
        vecMulVec (run.psiHat (fun _ => κ)) (star (run.psiHat (fun _ => κ)))) ≤
      2 * Real.sqrt (2 * n * η) + 4 * Real.sqrt η := by sorry

end AgnosticTNS.Aux.APX
