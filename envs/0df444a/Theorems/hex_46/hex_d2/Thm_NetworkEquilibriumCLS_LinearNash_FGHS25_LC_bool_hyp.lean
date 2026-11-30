-- Prove2me | Theorems.hex_46.hex_d2.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_bool_hyp
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.bool_hyp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:09.634513+00:00
-- url     : https://prove2.me/theorems/46d27826-9a4b-5d2d-be0d-eef6329e74fc
-- title:
--   Boolean-simulation gates of a slot of the robust mesa circuit
-- statement:
--   Throughout, $C=$ `tlBuild n m Γ B` is the robust truncated-linear mesa circuit of the definition file `NetworkEquilibriumCLS_LinearNash_FGHS25TL`. For a perturbation $\pi:\mathbb N\to\mathbb R$ and input $y\in\mathbb R^2$, $V_v=$ `tv C π y v` is the value of variable $v$ when gate $k$ (variable $k+2$) is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$, with $T_{[0,1]}(t)=\max(0,\min(1,t))$ written `clip`. The circuit has four slots $\sigma\in\{0,1,2,3\}$ of length $SL$, slot $\sigma$ starting at variable $2+\sigma\,SL$; $B$ is a well-formed Boolean circuit with $w=B.n\ge1$ input wires and $n\ge1$.
--
--   **Statement (Boolean-simulation gates).** For every slot $\sigma<4$, input $y$ and gate index $k<|B.\mathrm{gates}|$, the variable $2+\sigma SL+W_0+B.n+k$ is computed by the truncated-linear simulation `boolGate (2+σSL+W0) B.gates[k]` of the $k$-th Boolean gate. If that simulation gate is $(l,r,\alpha,\beta,\gamma)$, then
--   $$V_{2+\sigma SL+W_0+B.n+k}=T_{[0,1]}\big(\alpha V_l+\beta V_r+\gamma+\pi_{\sigma SL+W_0+B.n+k}\big).$$
--   The lemma identifies the gate at that position of `tlBuild`.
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

theorem bool_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) :
    ∀ k (hk : k < B.gates.length),
      tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + W0 n + B.n + k) =
      clip (((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).a : ℝ) *
          tv (tlBuild n m Γ B) π y (boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).l +
        ((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).b : ℝ) *
          tv (tlBuild n m Γ B) π y (boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).r +
        ((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).c : ℝ) +
        π (2 + σ * SL n m B + W0 n + B.n + k - 2)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
