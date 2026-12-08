-- Prove2me | Theorems.hex_07.hex_ec.Thm_RegChannelRenyi_corollary_4_4
-- name    : RegChannelRenyi.corollary_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:49:09.201039+00:00
-- url     : https://prove2.me/theorems/07ecf2e4-9bcf-5d64-872c-d89792529a6d
-- title:
--   Corollary 4.4 (REAT): limsup (1/n) D^{ε,out}_max(P_n‖Q_n) ≤ D^∞(N‖M)
-- statement:
--   Let $A_i\in\mathrm{CPTP}(R_{i-1}S_{i-1},R_iS_i)$ and $B_i\in\mathrm{CP}(R_{i-1}S_{i-1},R_iS_i)$, $i\ge1$, with $\bar A_i=\operatorname{tr}_{R_i}\circ A_i$ and $\bar B_i=\operatorname{tr}_{R_i}\circ B_i$. Assume $\bar B_i=T_i\circ\operatorname{tr}_{R_{i-1}}$ for completely positive maps $T_i$, and that for a fixed pair $N\in\mathrm{CPTP}(X,Y)$, $M\in\mathrm{CP}(X,Y)$ with $D_{\max}(N\|M)<\infty$ there are CPTP maps $U_i:R_{i-1}S_{i-1}\to K_iX$ and $V_i:K_iY\to S_i$ with $\bar A_i=V_i\circ(\mathcal I_{K_i}\otimes N)\circ U_i$ and $\bar B_i=V_i\circ(\mathcal I_{K_i}\otimes M)\circ U_i$ (149), where the finite systems $R_i,S_i,K_i$ may depend on $i$. Let $P_n=\operatorname{tr}_{R_n}\circ A_n\circ\dots\circ A_1$ and $Q_n=\operatorname{tr}_{R_n}\circ B_n\circ\dots\circ B_1$. Then for every $\varepsilon\in(0,1)$, $\limsup_{n\to\infty}\frac1nD^{\varepsilon,\mathrm{out}}_{\max}(P_n\|Q_n)\le D^\infty(N\|M)$ (150).
--
--   Differences from the source:
--   - encoding: maps A_i, B_i, T_i, U_i, V_i for i ≥ 1 and systems R_i, S_i (i ≥ 0), K_i (i ≥ 1) → index shifted by one: A i : R i S i → R (i+1) S (i+1) for i ≥ 0, K i for the paper’s K_{i+1}; the systems are dependent families of finite types; reason: same sequences; Lean indexes from 0
--   - encoding: channel D_max(E‖F) → D_max(J_E‖J_F) of the unnormalized Choi matrices; reason: the paper's identity D_max(E‖F) = D_max(J_E‖J_F) (p. 3)
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Corollary 4.4, p. 16

import Mathlib
import Definitions.hex_23.hex_4c.Def_RegChannelRenyi_Applications

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Corollary 4.4 (REAT, arXiv:2609.29885v1, p. 16). Let `A_i ∈ CPTP(R_{i−1}S_{i−1}, R_iS_i)`,
`B_i ∈ CP(R_{i−1}S_{i−1}, R_iS_i)`, `Ā_i = tr_{R_i} ∘ A_i`, `B̄_i = tr_{R_i} ∘ B_i`, with
`B̄_i = T_i ∘ tr_{R_{i−1}}` for CP maps `T_i`; let `N ∈ CPTP(X,Y)`, `M ∈ CP(X,Y)` with
`D_max(N‖M) < ∞` and CPTP `U_i : R_{i−1}S_{i−1} → K_iX`, `V_i : K_iY → S_i` with
`Ā_i = V_i ∘ (I_{K_i} ⊗ N) ∘ U_i` and `B̄_i = V_i ∘ (I_{K_i} ⊗ M) ∘ U_i` (149) (`K_i` may grow with
`i`); `P_n = tr_{R_n} ∘ A_n ∘ ⋯ ∘ A_1`, `Q_n = tr_{R_n} ∘ B_n ∘ ⋯ ∘ B_1`. Then for every
`ε ∈ (0,1)`, `limsup (1/n) D^{ε,out}_max(P_n‖Q_n) ≤ D^∞(N‖M)` (150). Here the paper's step `i`
(`i ≥ 1`) is index `i − 1`. -/
theorem corollary_4_4 {R S K : ℕ → Type} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B : ∀ i, MatrixMap (R i × S i) (R (i + 1) × S (i + 1)) ℂ)
    (Tm : ∀ i, MatrixMap (S i) (S (i + 1)) ℂ) (N M : MatrixMap X Y ℂ)
    (U : ∀ i, MatrixMap (R i × S i) (K i × X) ℂ) (V : ∀ i, MatrixMap (K i × Y) (S (i + 1)) ℂ)
    (hA : ∀ i, IsCPTP (A i)) (hB : ∀ i, (B i).IsCompletelyPositive)
    (hTm : ∀ i, (Tm i).IsCompletelyPositive)
    (hBT : ∀ i, (ptraceLeft (R (i + 1)) (S (i + 1))).comp (B i) =
      (Tm i).comp (ptraceLeft (R i) (S i)))
    (hN : IsCPTP N) (hM : M.IsCompletelyPositive) (hNM : channelDmax N M < ⊤)
    (hU : ∀ i, IsCPTP (U i)) (hV : ∀ i, IsCPTP (V i))
    (hAfac : ∀ i, (ptraceLeft (R (i + 1)) (S (i + 1))).comp (A i) =
      (V i).comp ((idTensor (K i) N).comp (U i)))
    (hBfac : ∀ i, (ptraceLeft (R (i + 1)) (S (i + 1))).comp (B i) =
      (V i).comp ((idTensor (K i) M).comp (U i)))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.limsup (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) *
        dmaxOut ε ((ptraceLeft (R n) (S n)).comp (chainComp A n))
          ((ptraceLeft (R n) (S n)).comp (chainComp B n))) atTop ≤ regRelEnt N M := by sorry

end RegChannelRenyi
