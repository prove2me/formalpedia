-- Prove2me | Theorems.hex_20.hex_21.Thm_FebitNonlocal_theorem_B_3
-- name    : FebitNonlocal.theorem_B_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:53.293754+00:00
-- url     : https://prove2.me/theorems/2021983e-bda0-56a8-957b-d715474c7f22
-- title:
--   Theorem B.3 — no local qubit (boson, distinguishable-particle) strategy reproduces all five fermionic rewiring distributions $P^l_f$
-- statement:
--   Consider the three-party rewiring experiment: parties $A,B,C$ prepare states on $\alpha_R\alpha_L$, $\beta_R\beta_L$, $\gamma_R\gamma_L$, keep the half $R$ and send the half $L$; the referee redistributes the halves according to a hidden wiring $l\in\{ABC,ACB,AB,AC,BC\}$ ($ABC$: $A\leftarrow\gamma_L$, $B\leftarrow\alpha_L$, $C\leftarrow\beta_L$; $ACB$: $A\leftarrow\beta_L$, $C\leftarrow\alpha_L$, $B\leftarrow\gamma_L$; in $AB$, $AC$, $BC$ two parties exchange halves and the third gets its own half back), each party receives an input $x_i\in\{0,1\}$ and outputs $a_i\in\{0,1_-,1_+,2\}$. Let $P^l_f$ be the distributions of the fermionic strategy: one fermion per party in $(f^\dagger_{\theta_L}+f^\dagger_{\theta_R})|\Omega)/\sqrt2$ (B.4) and the even local measurements (B.6) with the coefficients (B.17) for $A$ and (B.18) for $B$, $C$.
--
--   Then no local qubit (Q-QIT: qubits, bosons or distinguishable particles) strategy reproduces all five distributions $\{P^l_f\}_{l\in\{ABC,ACB,AB,AC,BC\}}$ simultaneously: there are no Hilbert spaces $H_{\theta R},H_{\theta L}$ of any dimension, unit vectors $\psi_\theta\in H_{\theta R}\otimes H_{\theta L}$ prepared independently by the three parties, and projective measurements $\Pi^{(\theta')}_{i,a|x}$ of each party $i$ on (received half of $\theta'$) $\otimes$ (own half) — depending on the input and on the sender $\theta'$ of the received half, but not on $l$ — such that $\big\|\big(\bigotimes_i\Pi^{(\sigma_l(i))}_{i,a_i|x_i}\big)(\psi_\alpha\otimes\psi_\beta\otimes\psi_\gamma)\big\|^2=P^l_f(a\mid x)$ for all five wirings, all outputs $a$ and all inputs $x$.
--
--   Differences from the source:
--   - reading: "any local qubits strategy within the same scenario" → `LocalQStrategy 3` with `IsValid`: one pure state per party on H_{θR} ⊗ H_{θL}, PVMs of each party on (received half) ⊗ (own half) depending on the input and on the sender of the received half, never on the wiring; reason: the model of Sections A.1 and B (pure states |ψ_θ⟩, PVMs Π̂) and Section G, p. 38: "any admissible variation in the measurement strategy can only arise from differences in the incoming subsystem"
--   - generalization: local Hilbert spaces C^{d_i} or separable infinite-dimensional (Section A.1) → ℓ²(ι) for an arbitrary index type ι in an arbitrary universe (any dimension); reason: a nonexistence statement over a larger class of strategies; finite and separable spaces are ℓ²(Fin d) and ℓ²(ℕ), so the paper's statement is the special case
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: fermionic Fock space of the modes α_R, α_L, β_R, β_L, γ_R, γ_L with CAR (A.12), wedge-product state (E.1), even local projectors (B.6) → Jordan–Wigner matrices on configurations Fin (2N) → Bool, mode order 0_R < 0_L < 1_R < ⋯ (`ann`, `cre`, `numOp`, `fermiState`, `fermiProj`); P^σ_f(a|x) = Re (ψ| Π₀ ⋯ Π_{N-1} |ψ); reason: the Jordan–Wigner matrices satisfy the CAR; every local projector is even, so P_f does not depend on the mode order (checked numerically, numerics/check2.py)
-- source:
--   arXiv:2606.12363v1, Theorem B.3, p. 23

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_5f.hex_7e.Def_FebitNonlocal_Fermion

universe u

namespace FebitNonlocal

/-- **Theorem B.3** (No local qubits simulation of the fermionic game; arXiv:2606.12363v1,
p. 23). The family `{P^l_f}_{l ∈ {ABC, ACB, AB, AC, BC}}` of fermionic distributions, with the
measurement coefficients (B.17) for party `A` and (B.18) for `B`, `C`, cannot be simultaneously
reproduced by any local qubit (Q-QIT) strategy: independently prepared pure states on Hilbert
spaces of arbitrary dimension and projective measurements that depend on the input and on the
sender of the received half, but not on the wiring. -/
theorem theorem_B_3 :
    ¬ ∃ S : LocalQStrategy.{u} 3, S.IsValid ∧
      ∀ σ ∈ wirings3, ∀ (a : Fin 3 → Outcome) (x : Fin 3 → Fin 2),
        S.prob σ a x = fermiProb (paperCoeffs 3) σ a x := by sorry

end FebitNonlocal
