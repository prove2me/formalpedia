-- Prove2me | Theorems.hex_3b.hex_37.Thm_LatticeLindbladSim_lemma_D_1
-- name    : LatticeLindbladSim.lemma_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:35.479889+00:00
-- url     : https://prove2.me/theorems/3b378c63-48f0-5013-8775-2c12463984b7
-- title:
--   Lemma D.1 (corrected: ⌈log₂T⌉ register, max(1,δ)) — time-register-controlled e^{−iHτδ} with O((1 + αT max(1,δ)) log(1/ε)) calls
-- statement:
--   There is a constant $C>0$ such that for all $n,n_H$, $\alpha>0$, $\delta>0$, $T\ge1$ and $0<\varepsilon<1$ there is an oracle circuit on $n+\lceil\log_2T\rceil+n_a$ qubits (system, time register, ancillas), with at most $C(1+\alpha T\max(1,\delta))\log(2/\varepsilon)$ calls to $U_H$ and at most $C(1+\alpha T\max(1,\delta))\log(2T)\log(2/\varepsilon)$ other one- and two-qubit gates, such that for every Hamiltonian $H$ on $n$ qubits and every $(\alpha,0)$-block-encoding $U_H$ of $H$ with $n_H$ ancillas, its unitary $U_{H\text{-}EVOL}$ satisfies $\|\langle0|_aU_{H\text{-}EVOL}|\tau\rangle|\psi\rangle|0\rangle_a-|\tau\rangle e^{-iH\tau\delta}|\psi\rangle\|\le\varepsilon$ for every $\tau\in[0:T)$ and every unit vector $\psi$.
--
--   Differences from the source:
--   - correction: a time register of ⌊log₂T⌋ qubits → ⌈log₂T⌉ qubits (Nat.clog 2 T), τ stored in binary; reason: ⌊log₂T⌋ qubits cannot hold τ = 2 when T = 3; the proof's Eq. (200) itself sums over m + 1 bits
--   - correction: O(αT log(1/ε)) calls and O(αT log T log(1/ε)) gates → C(1 + αT max(1,δ)) log(2/ε) calls and C(1 + αT max(1,δ)) log(2T) log(2/ε) gates; reason: false for δ ≫ 1: implementing e^{−iHδ} (τ = 1, T = 2) from a block-encoding with ‖H‖ = α needs Ω(αδ) calls (no fast-forwarding), while the proof gives O(α2^mδ log(1/ε)); max(1,δ) restores it and equals the printed bound for δ ≤ 1, every use in the paper; the additive 1 keeps the bound meaningful when αT → 0. Excluded case of the printed form: δ > 1
--   - reading: 'can be implemented with … calls to U_H' → an oracle circuit (QCirc) whose structure depends only on n, n_H, α, δ, T, ε; U_H enters only through calls (U_H, U_H†, controlled; each counts once); reason: the standard query model; the circuit cannot depend on the unknown H
--   - reading: (α,0)-block-encoding (Definition 3.20) → U_H unitary with α⟨0|U_H|0⟩ = H exactly, H Hermitian; reason: ε = 0 in Definition 3.20
-- source:
--   arXiv:2609.36203v1, Lemma D.1, p. 42

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma D.1** (arXiv:2609.36203v1, p. 42), corrected: a `⌈log₂ T⌉`-qubit time register and a
factor `max(1, δ)` (and an additive `1`) in the cost. There is a constant `C > 0` such that for all
`n`, `n_H`, `α > 0`, `δ > 0`, `T ≥ 1` and `0 < ε < 1` there is an oracle circuit on
`n + ⌈log₂ T⌉ + n_a` qubits (system, time register, ancillas) with at most
`C(1 + αT max(1,δ)) log(2/ε)` calls to `U_H` and at most `C(1 + αT max(1,δ)) log(2T) log(2/ε)` other one-
and two-qubit gates such that, for every Hamiltonian `H` on `n` qubits and every `(α, 0)`-block-encoding
`U_H` of `H` with `n_H` ancillas, the unitary `U_{H-EVOL}` of the circuit satisfies
`‖⟨0|_a U_{H-EVOL} |τ⟩|ψ⟩|0⟩_a − |τ⟩ e^{−iHτδ}|ψ⟩‖ ≤ ε` for every `τ ∈ [0 : T)` and every unit vector `ψ`. -/
theorem lemma_D_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n nH T : ℕ) (α δ ε : ℝ), 0 < α → 0 < δ → 1 ≤ T → 0 < ε → ε < 1 →
        ∃ (na : ℕ) (c : QCirc (Fin n ⊕ (Fin (Nat.clog 2 T) ⊕ Fin na)) (fun _ => 2) Unit
            (fun _ => (Fin n → Fin 2) × (Fin nH → Fin 2))),
          (c.callCount : ℝ) ≤ C * (1 + α * T * max 1 δ) * Real.log (2 / ε) ∧
          (c.gateCount : ℝ) ≤
            C * (1 + α * T * max 1 δ) * Real.log (2 * T) * Real.log (2 / ε) ∧
          ∀ (H : Op (Fin n → Fin 2)) (UH : Op ((Fin n → Fin 2) × (Fin nH → Fin 2))),
            H.IsHermitian → UH ∈ Matrix.unitaryGroup _ ℂ →
            (∀ x y, (α : ℂ) * UH (x, 0) (y, 0) = H x y) →
            ∀ (τ : ℕ), τ < T → ∀ ψ : (Fin n → Fin 2) → ℂ, vecNorm ψ = 1 →
              let U := c.unitary fun _ => UH
              let cfg (σ : Fin n → Fin 2) (tb : Fin (Nat.clog 2 T) → Fin 2) :
                  RCfg (fun _ : Fin n ⊕ (Fin (Nat.clog 2 T) ⊕ Fin na) => 2) :=
                fun r => match r with
                  | .inl i => σ i
                  | .inr (.inl i) => tb i
                  | .inr (.inr _) => 0
              vecNorm (fun q : (Fin n → Fin 2) × (Fin (Nat.clog 2 T) → Fin 2) =>
                (∑ σ', U (cfg q.1 q.2) (cfg σ' (bitsOf (Nat.clog 2 T) τ)) * ψ σ') -
                  if q.2 = bitsOf (Nat.clog 2 T) τ then
                    (NormedSpace.exp ((-Complex.I * ((τ : ℝ) * δ : ℝ)) • H) *ᵥ ψ) q.1
                  else 0) ≤ ε := by sorry

end LatticeLindbladSim
