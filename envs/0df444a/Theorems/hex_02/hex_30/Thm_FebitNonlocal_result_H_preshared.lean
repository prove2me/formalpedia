-- Prove2me | Theorems.hex_02.hex_30.Thm_FebitNonlocal_result_H_preshared
-- name    : FebitNonlocal.result_H_preshared
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:43.285739+00:00
-- url     : https://prove2.me/theorems/02306a3f-29f7-51de-b7b5-1a9657d343b2
-- title:
--   Result (Supplemental Material H) (corrected: outcome labels of Section C) — a shared 12-qubit state of the 4-dim code space (H.6) lets local qubit operations reproduce all $P^l_f$; it is entangled
-- statement:
--   Represent each fermionic mode by two qubits (12 qubits) and the fermionic edge and vertex operators by the local qubit operators $\hat A_{jk}$, $\hat B_k$ of (H.3) on the graph $G$ of Fig. S7, with $\hat H_{jk}=\tfrac12\hat A_{jk}(\hat B_j\hat B_k-1)$ and $\hat n_k=(1-\hat B_k)/2$ (H.2). Then:
--
--   1. the ten conditions (H.6) define a four-dimensional stabilizer code space $\mathcal C_{\rm init}$;
--   2. for every unit $|\psi_{\rm init}\rangle\in\mathcal C_{\rm init}$, sharing it and running the rest of the protocol of Section C locally with the encoded operators — each party $\theta$ applies $e^{-i(\pi/4)\hat H_{\theta_R\theta_L}}$, the halves are redistributed according to $l$, each party applies $e^{-i\alpha_{i,x_i}\hat H_{iR\,iL}}$ (C.3)-(C.5) to the two modes it holds (choosing $\hat A$ according to the sender of the received mode) and measures the encoded occupations $(\hat n_{iR},\hat n_{iL})$, read as $(0,0)\mapsto0$, $(1,0)\mapsto1_+$, $(0,1)\mapsto1_-$, $(1,1)\mapsto2$ — reproduces the fermionic distribution $P^l_f$ (coefficients (B.17), (B.18)) for every $l\in\{ABC,ACB,AB,AC,BC\}$;
--   3. every nonzero $|\psi_{\rm init}\rangle\in\mathcal C_{\rm init}$ contains entanglement between the parties: it is not a product of states of the three parties' initial four-qubit blocks $\{\theta_R,\theta'_R,\theta_L,\theta'_L\}$.
--
--   Differences from the source:
--   - correction: Section C, Step 5 (p. 25): occupation outcomes 01 ↦ 1₊, 10 ↦ 1₋ with |01)_{iRiL} = f†_{iL}|Ω) (C.1) → (n_{iR}, n_{iL}) = (1,0) ↦ 1₊ and (0,1) ↦ 1₋; reason: by (C.6), U^{(2)†}|01)_{iRiL} = (cos α f†_{iL} − sin α f†_{iR})|Ω), i.e. (u, v) = (cos α, −sin α); for B, C with x = 0 (α = π/2) this is (0, −1) = (u⁻, v⁻) of (B.18), and for A with x = 0 (α = 3π/8) it is (u⁻_{1,0}, v⁻_{1,0}) of (B.17); with the printed labels the protocol (fermionic, and hence encoded) differs from P^l_f by up to 1/4 in some probabilities, with the swapped labels it reproduces P^l_f exactly (numerics/checkH.py, checkH3.py). Nothing is excluded: the labels are a convention of the construction
--   - reading: "Sharing this state initially between the parties allows them to implement the rest of the protocol locally by using the operators defined above" → the Section C protocol (gates (C.2)-(C.5), occupation measurement) with H_{jk} ↦ Ĥ_{jk}, n_k ↦ n̂_k, from ψ_init, reproduces P^l_f in every wiring; reason: the construction of Section H as printed in (H.1)-(H.6), (C.2)-(C.5); the sender-dependence of Â is the appended sender register (p. 46)
--   - reading: Ĥ_{iR iL} for a party that receives its own half back (no edge (θ_L, θ_R) in (H.3)) → Ĥ_{θ_L θ_R} := −Ĥ_{θ_R θ_L}; reason: H_{jk} = i(f†_j f_k − f†_k f_j) is antisymmetric in (j, k); the graph G has the undirected edge {θ_R, θ_L}
--   - reading: "must contain entanglement between the parties" → not a product ψ(t) = Π_θ g_θ(t restricted to block θ) over the three initial four-qubit blocks; reason: the parties hold blocks {θ_R, θ′_R, θ_L, θ′_L} when ψ_init is shared
--   - encoding: qubit names θ_R, θ′_R, θ_L, θ′_L, θ ∈ {α, β, γ} → (θ, side, copy) ∈ Fin 3 × Fin 2 × Fin 2 with side 0 = R, 1 = L and copy 0 = unprimed, 1 = primed; e^{−iαĤ} as `NormedSpace.exp`; reason: relabelling
--   - encoding: fermionic Fock space of the modes α_R, α_L, β_R, β_L, γ_R, γ_L with CAR (A.12), wedge-product state (E.1), even local projectors (B.6) → Jordan–Wigner matrices on configurations Fin (2N) → Bool, mode order 0_R < 0_L < 1_R < ⋯ (`ann`, `cre`, `numOp`, `fermiState`, `fermiProj`); P^σ_f(a|x) = Re (ψ| Π₀ ⋯ Π_{N-1} |ψ); reason: the Jordan–Wigner matrices satisfy the CAR; every local projector is even, so P_f does not depend on the mode order (checked numerically, numerics/check2.py)
-- source:
--   arXiv:2606.12363v1, Supplemental Material H, pp. 44-47 (with Supplemental Material C, pp. 24-25)

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_5f.hex_7e.Def_FebitNonlocal_Fermion
import Definitions.hex_8b.hex_01.Def_FebitNonlocal_Encoding

namespace FebitNonlocal

open Encoding

/-- **Bosonic simulation using pre-shared entanglement** (Supplemental Material H,
arXiv:2606.12363v1, pp. 44-47; corrected outcome labels of Section C). With two qubits per
fermionic mode (12 qubits), the encoded operators `Â_{jk}`, `B̂_k` of (H.3) and
`Ĥ_{jk} = ½Â_{jk}(B̂_jB̂_k − 1)`, `n̂_k = (1 − B̂_k)/2` (H.2):
(1) the ten conditions (H.6) define a four-dimensional stabilizer code space `𝒞_init`;
(2) for every unit `|ψ_init⟩ ∈ 𝒞_init`, running the fermionic protocol of Section C with the
encoded operators — each party `θ` applies `e^{−i(π/4)Ĥ_{θ_Rθ_L}}`, the halves are redistributed,
each party applies `e^{−iα_{i,xᵢ}Ĥ_{iR iL}}` to the pair it holds (choosing `Â` by the sender) and
measures the encoded occupations — reproduces `P^l_f` (coefficients (B.17), (B.18)) for every
wiring `l ∈ {ABC, ACB, AB, AC, BC}`;
(3) every nonzero `|ψ_init⟩ ∈ 𝒞_init` is entangled between the parties: it is not a product of
states of the three parties' initial four-qubit blocks `{θ_R, θ'_R, θ_L, θ'_L}`. -/
theorem result_H_preshared :
    Module.finrank ℂ codeSpace = 4 ∧
    (∀ ψ ∈ codeSpace, ∑ t, ‖ψ t‖ ^ 2 = 1 →
      ∀ σ ∈ wirings3, ∀ (a : Fin 3 → Outcome) (x : Fin 3 → Fin 2),
        encProb ψ σ a x = fermiProb (paperCoeffs 3) σ a x) ∧
    (∀ ψ ∈ codeSpace, ψ ≠ 0 →
      ¬ ∃ g : Fin 3 → (Fin 2 × Fin 2 → Bool) → ℂ,
        ∀ t : QConf, ψ t = ∏ θ, g θ (fun p => t (θ, p))) := by sorry

end FebitNonlocal
