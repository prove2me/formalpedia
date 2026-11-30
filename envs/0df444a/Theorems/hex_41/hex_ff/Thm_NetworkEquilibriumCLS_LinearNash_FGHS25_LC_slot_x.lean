-- Prove2me | Theorems.hex_41.hex_ff.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_slot_x
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.slot_x
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:13.68213+00:00
-- url     : https://prove2.me/theorems/41ff34b8-3e31-5cfa-867f-d0b7019946e8
-- title:
--   Correctness of one parity slot of the robust mesa circuit
-- statement:
--   Throughout, $C=$ `tlBuild n m Γ B` is the robust truncated-linear mesa circuit of the definition file `NetworkEquilibriumCLS_LinearNash_FGHS25TL`. For a perturbation $\pi:\mathbb N\to\mathbb R$ and input $y\in\mathbb R^2$, $V_v=$ `tv C π y v` is the value of variable $v$ when gate $k$ (variable $k+2$) is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$, with $T_{[0,1]}(t)=\max(0,\min(1,t))$ written `clip`. The circuit has four slots $\sigma\in\{0,1,2,3\}$ of length $SL$, slot $\sigma$ starting at variable $2+\sigma\,SL$; $B$ is a well-formed Boolean circuit with $w=B.n\ge1$ input wires and $n\ge1$.
--
--   **Statement (correctness of one slot).** Assume:
--
--   1. $\Gamma\ge0$, $a(q)\in[0.45,0.55]$ and $|g(q)_i|\le1/100$ for the data $a=$ `circA`, $g=$ `circG` encoded by $B$, and $2n\le B.n$, $5m\le B.n$;
--   2. $|\pi_k|\le\delta$, $\theta\le 1/1000$, $2^{n+7}(n+m+10)\delta\le1/1000$ and $(8\Gamma n+200(n+m+10))\delta\le\theta$;
--   3. for the slot $\sigma<4$, the two extraction blocks satisfy `ExtRes` with errors $|E_0|,|E_1|\le n\delta$;
--   4. $c$ is a real with $|c|\le4\delta$.
--
--   Let $O$ be the slot's output variable $2+\sigma SL+SL-1$. For $q$ of parity $\sigma$, let $M_q(x)$ be the mesa at grid point $q$ (grid spacing $1/N$, $N=2^n-1$, slope $\Gamma$), with heights $a(q)+\kappa_d(q)$ ($\kappa=$ `kap`, the perturbation offsets plus $c$) and gradient $g(q)$. Then for every $x\in[0,1]^2$:
--
--   1. $V_O\ge0$;
--   2. either $V_O+c\le\theta$, or $V_O+c\le M_q(x)$ for some grid point $q$ of parity $\sigma$;
--   3. for every grid point $q$ of parity $\sigma$ with $\|x-q\|_\infty<\tfrac{3}{4N}$ and $2\theta\le M_q(x)\le1-\theta$, we have exactly $V_O+c=M_q(x)$.
--
--   This is the slot analysis behind FGHS25 Lemma 5.1. Away from digit boundaries the slot decodes the nearest grid point of its parity and outputs that point's mesa. Near boundaries the dirty detector forces the output to $0$, and in every case the output never exceeds an actual mesa value.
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

theorem slot_x (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (h2n : 2 * n ≤ B.n)
    (h5m : 5 * m ≤ B.n) (hΓ : 0 ≤ (Γ : ℝ))
    (hA : ∀ q : GQ n, 0.45 ≤ circA n m B q ∧ circA n m B q ≤ 0.55)
    (hG : ∀ q i, |circG n m B q i| ≤ 1 / 100)
    (π : ℕ → ℝ) (δ θ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hθ : θ ≤ 1 / 1000)
    (hδ1 : 2 ^ (n + 7) * ((n + m + 10) * δ) ≤ 1 / 1000)
    (hδ2 : (8 * (Γ : ℝ) * n + 200 * (n + m + 10)) * δ ≤ θ)
    (σ : ℕ) (hσ : σ < 4) (c : ℝ) (hc : |c| ≤ 4 * δ) (E0 E1 : ℝ) (hE0b : |E0| ≤ n * δ) (hE1b : |E1| ≤ n * δ)
    (hE0 : ExtRes n 0 ((σ % 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B) δ E0)
    (hE1 : ExtRes n 1 ((σ / 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v)
      (2 + σ * SL n m B + XL n) δ E1)
    (x : Fin 2 → ℝ) (hx : InCube x) :
    0 ≤ tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) ∧
    (tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c ≤ θ ∨
      ∃ q : GQ n, q.1.val % 2 = σ % 2 ∧ q.2.val % 2 = σ / 2 ∧
        tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c ≤
          mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x) ∧
    (∀ q : GQ n, q.1.val % 2 = σ % 2 → q.2.val % 2 = σ / 2 →
      dInf x (gridPt (2 ^ n - 1) q) < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ)) →
      2 * θ ≤ mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x →
      mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x
        ≤ 1 - θ →
      tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c =
        mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
