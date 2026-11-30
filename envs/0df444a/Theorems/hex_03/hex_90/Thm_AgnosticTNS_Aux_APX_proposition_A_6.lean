-- Prove2me | Theorems.hex_03.hex_90.Thm_AgnosticTNS_Aux_APX_proposition_A_6
-- name    : AgnosticTNS.Aux.APX.proposition_A_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:36:04.635023+00:00
-- url     : https://prove2.me/theorems/03900b00-a28d-5ca9-ac0a-339bfee0d66c
-- title:
--   Proposition A.6: correctness of the TTN learner
-- statement:
--   This is the correctness guarantee of the TTN learner.
--
--   Let $T$ be a tree on the vertex set $[n]$, rooted at a vertex $r$. Let $d\ge2$, $\chi\ge1$, and $\kappa=\max\{1,\lceil\log_d\chi\rceil\}$. For a vertex $u$, let $V_u$ be the vertex set of the rooted subtree $T_u$, consisting of the vertices whose path to $r$ passes through $u$, and let $\mathrm{ch}(u)$ be the set of children of $u$. Algorithm 6 (LearnTTN) processes the vertices from the leaves to the root. When it processes $u$, it forms
--   $$
--   M_u=\{u\}\cup\bigcup_{v\in\mathrm{ch}(u)}R_v .
--   $$
--   If $|M_u|\le\kappa$ it sets $R_u=M_u$. Otherwise it chooses $R_u\subseteq M_u$ with $u\in R_u$ and $|R_u|=\kappa$. It then picks a unitary $\tilde U_u$ on $M_u$ that maps the span of the $\chi$ leading eigenvectors of the tomography estimate $\hat\sigma_u$ into $|0\rangle_{Q_u}\otimes\mathcal H_{R_u}$, and projects $Q_u=M_u\setminus R_u$ onto $|0\rangle$. Equivalently, it is Algorithm 1 run along the learning sequence whose steps are the vertices in a leaves-to-root order, with $S_u=V_u$, $F_u=\{u\}$, $I_u=\mathrm{ch}(u)$, residual size $\kappa$ and retained rank $\chi$. Finally, $\hat\tau$ is tomography of $R_r$, $|\hat\phi\rangle$ is a normalised top eigenvector of $\hat\tau$, and the output is
--   $$
--   |\hat\psi\rangle=U_1^\dagger U_2^\dagger\cdots U_c^\dagger\big(|0^{|Q_c|}\rangle_{Q_c}\otimes|\hat\phi\rangle_{R_r}\big).
--   $$
--
--   **Proposition A.6.** Let $|\psi\rangle\in\mathcal S_d(T,\chi)$ be a normalised tree tensor network state. Assume every Sub-Tomography call succeeds with trace-norm error at most $\eta$. If
--   $$
--   0\le\eta\le\frac1{8n},
--   $$
--   then
--   $$
--   \big\||\psi\rangle\langle\psi|-|\hat\psi\rangle\langle\hat\psi|\big\|_1\le2\sqrt{2n\eta}+4\sqrt\eta .
--   $$
--
--   With $\eta=\epsilon^2/(128n)$ the right-hand side is at most $\epsilon$ for every $\epsilon\in(0,1]$. This is the accuracy statement behind TTN state tomography (Theorem 4.10).
--
--   **Formalization Note** Steps are indexed by `Fin Ls.L`. The bijection `σ : Fin Ls.L ≃ Fin n` sends a step to the vertex it processes. The learning sequence is pinned down by `hF` ($F_u=\{u\}$), `hS` ($v\in S_u$ iff every walk from $v$ to $r$ visits $u$, i.e. $S_u=V_u$) and `hI` (the children of $u$ are the neighbours $v$ of $u$ with $v\in V_u$). The run is any `Run` with `Run.IsValid (fun _ => κ) (fun _ => χ)` that keeps $u\in R_u$ at compressing steps (`hR`). Any leaves-to-root processing order and any root are allowed, which includes the depth order and the degree-one root chosen in Algorithm 6. Accuracy is `Run.IsAccurate (fun _ => κ) ρ (fun _ => η) η` with $\rho=|\psi\rangle\langle\psi|$. The output is `Run.psiHat (fun _ => κ)`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.2, Algorithm 6 (LearnTTN, p.72), Proposition A.6, Eqs. (A.51)-(A.71), pp.74-75

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_76.hex_66.Def_AgnosticTNS_Run_IsAccurate
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix

namespace AgnosticTNS.Aux.APX

theorem proposition_A_6 {n d : ℕ} (hd : 2 ≤ d) (χ : ℕ) (hχ : 1 ≤ χ) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (r : Fin n) (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d T χ)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n) (σ : Fin Ls.L ≃ Fin n)
    (hF : ∀ i, Ls.F i = {σ i})
    (hS : ∀ i v, v ∈ Ls.S i ↔ ∀ w : T.Walk v r, σ i ∈ w.support)
    (hI : ∀ i j, j ∈ Ls.I i ↔ T.Adj (σ i) (σ j) ∧ ∀ w : T.Walk (σ j) r, σ i ∈ w.support)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card → σ i ∈ run.R i)
    (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (8 * n))
    (hacc : run.IsAccurate (fun _ => κ) (vecMulVec ψ (star ψ)) (fun _ => η) η) :
    WildeQIT.traceNorm (vecMulVec ψ (star ψ) -
        vecMulVec (run.psiHat (fun _ => κ)) (star (run.psiHat (fun _ => κ)))) ≤
      2 * Real.sqrt (2 * n * η) + 4 * Real.sqrt η := by sorry

end AgnosticTNS.Aux.APX
