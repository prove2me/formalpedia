-- Prove2me | Theorems.hex_3d.hex_ac.Thm_FTInterfacesQLDPC_lemma_27
-- name    : FTInterfacesQLDPC.lemma_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:32.568085+00:00
-- url     : https://prove2.me/theorems/3dac31d3-4931-5edd-b432-cbc6a729fb65
-- title:
--   Lemma 27 — interface $\Gamma_{r,1}$ to bare qubits (corrected: $\tilde T_{\Gamma_{r,1}}$ in eq. (58))
-- statement:
--   Assume the standing assumptions of Section 4. There are a threshold $\delta_{\rm th}>0$ and constants $\mu,c,c'>0$ such that for every level $r\ge1$ there are $\lambda_r,\lambda'_r>0$ and bounds $x_r,d_r$ (depending only on $r$) with the following property. For every reference $R$ and every channel $\mathcal N$ on one block of $C_r$ and $R$ with $|\mathcal N|_{\rm red}\le\mu n_r$, there is a circuit $\Gamma_{r,1}$ with $n_r$-qubit input and $m_r$-qubit output, working on at most $x_r$ qubits and of depth at most $d_r$, such that for every $0<\delta<\delta_{\rm th}$ and every choice of the fault channels
--   $$(\tilde{\mathcal T}_{\Gamma_{r,1}}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r\otimes\mathcal I[R])=(1-\tau_r)\,\mathcal V+\tau_r\,(\mathcal Z_{r\to1}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r\otimes\mathcal I[R])$$
--   (eq. (58)), where $\tau_r\in[0,1]$ with $\tau_r\le\lambda_r(c\delta)^{c'm_r}$, $\mathcal V$ is a local stochastic channel with parameter $\delta'=\lambda'_r\delta$ with respect to the $m_r$ output qubits, and $\mathcal Z_{r\to1}$ is a channel from $n_r$ to $m_r$ qubits.
--
--   This is the last stage of the decoding interface, applied at a fixed small level, where the output noise is genuinely local stochastic.
--
--   Differences from the source:
--   - encoding: r = O(1): qubit count, depth, λ_r and λ'_r depending only on r → δ_th, μ, c, c' uniform; for every r ≥ 1 there are λ_r, λ'_r and bounds x_r, d_r on the qubit count and depth, chosen before the reference, the gauge state, N and δ; reason: the statement is used for one fixed r in Theorem 25; 'depending only on r' means uniform in everything else
--   - correction: eq. (58) writes T̃_{Γ_{r,r'}} on the left-hand side → T̃_{Γ_{r,1}}, the circuit of the lemma; reason: typo: the lemma introduces Γ_{r,1} in the preceding sentence and r' does not occur in it
--   - encoding: (1 − τ_r) V ∘ (I_{m_r} ⊗ I[R]) → (1 − τ_r) V; reason: the composition with the identity is the identity
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
--   - reading: the decoder outputs a valid correction (residual equivalent to the identity) → the residual error commutes with the checks and acts trivially on the protected logical qubits (a stabilizer times a gauge operator); reason: Section 3.1 uses the subsystem code C_r with distance (46), so only the protected logical qubits must be restored
--   - reading: d_min^{(r)}, the minimum distance of the subsystem code → every Pauli commuting with the checks and acting non-trivially on the protected logical qubits has weight ≥ β n_r (dressed distance); reason: the paper does not define the subsystem distance beyond eq. (9); this is the standard notion and equals eq. (9) without gauge qubits
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: τ an error probability → 0 ≤ τ ≤ 1; reason: τ weighs a convex mixture of channels
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
-- source:
--   arXiv:2602.16948v2, Lemma 27, pp. 24-25

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Lemma 27 (arXiv:2602.16948v2, pp. 24–25), interface `Γ_{r,1}` to bare qubits. Under the
standing assumptions of Section 4 there are a threshold `δ_th > 0` and constants `μ, c, c' > 0`
such that for every level `r` (the paper's `r = O(1)`: everything else may depend on `r` only)
there are `λ_r, λ'_r > 0` and bounds `x_r, d_r` on the qubit count and depth such that: for every
reference `R` and channel `N` on one block of `C_r` with `|N|_red ≤ μ n_r`, there
is a circuit `Γ_{r,1}` with `n_r`-qubit input and `m_r`-qubit output, on at most `x_r` qubits and of
depth at most `d_r`, such that for every gauge state `η`, every `δ < δ_th` and every choice of the fault channels,
`(T̃_{Γ_{r,1}} ⊗ I[R]) ∘ N ∘ (E_r ⊗ I[R]) = (1 - τ_r) V ∘ (I_{m_r} ⊗ I[R]) +
τ_r (Z_{r→1} ⊗ I[R]) ∘ N ∘ (E_r ⊗ I[R])` (eq. (58)) with `τ_r ∈ [0,1]`,
`τ_r ≤ λ_r (c δ)^{c' m_r}`, `V` local stochastic with parameter `λ'_r δ` with respect to the
`m_r` output qubits, and `Z_{r→1}` a channel from `n_r` to `m_r` qubits. -/
theorem lemma_27 (S : Setting) (hS : S.Holds) :
    ∃ δth μ c c' : ℝ, 0 < δth ∧ 0 < μ ∧ 0 < c ∧ 0 < c' ∧
      ∀ r : ℕ, 1 ≤ r → ∃ (lam lam' : ℝ) (xr dr : ℕ), 0 < lam ∧ 0 < lam' ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (N : Chan (Qb (Fin (S.fam.n r)) × R) (Qb (Fin (S.fam.n r)) × R)),
        IsChannel N →
        ChanRedWeightLE (S.fam.code r) (Equiv.refl _) (μ * S.fam.n r) N →
      ∃ Γ : IOCircuit (Fin (S.fam.n r)) (Fin (S.fam.m r)),
        Γ.circ.qubitCount ≤ xr ∧ Γ.circ.d ≤ dr ∧
        ∀ η : Matrix (Qb (Fin (S.fam.code r).g)) (Qb (Fin (S.fam.code r).g)) ℂ, IsDensity η →
        ∀ δ : ℝ, 0 < δ → δ < δth → ∀ Z : Γ.circ.Faults, Γ.circ.ValidFaults Z →
        ∃ (τ : ℝ) (V : Chan (Qb (Fin (S.fam.m r)) × R) (Qb (Fin (S.fam.m r)) × R))
          (Zc : Chan (Qb (Fin (S.fam.n r))) (Qb (Fin (S.fam.m r)))),
          0 ≤ τ ∧ τ ≤ 1 ∧ τ ≤ lam * (c * δ) ^ (c' * S.fam.m r) ∧
          IsLocalStochastic1 (lam' * δ) V ∧ IsChannel Zc ∧
          withRef R (Γ.io.noisy δ Z) ∘ N ∘ withRef R ((S.fam.code r).enc η) =
            mix τ V (withRef R Zc ∘ N ∘ withRef R ((S.fam.code r).enc η)) := by sorry

end FTInterfacesQLDPC
