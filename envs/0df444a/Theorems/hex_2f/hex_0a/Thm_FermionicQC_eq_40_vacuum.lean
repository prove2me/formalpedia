-- Prove2me | Theorems.hex_2f.hex_0a.Thm_FermionicQC_eq_40_vacuum
-- name    : FermionicQC.eq_40_vacuum
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:25.339821+00:00
-- url     : https://prove2.me/theorems/2f0a1bb4-e0b2-5054-b665-4065d534c175
-- title:
--   Sec. 8, Eq. (40) (p. 16) — Eq. (40): the code state representing the vacuum |0,…,0⟩
-- statement:
--   For a connected graph, orientation and edge orders: the states $|\xi\rangle\in L$ with $\tilde B_k|\xi\rangle=|\xi\rangle$ for all $k$ form a one-dimensional space (so $|\xi\rangle$ is unique up to a scalar); $B_k=-ic_{2k}c_{2k+1}=1-2a_k^\dagger a_k$; and for every $J$ of the isomorphism $\mu$, $J|0,\dots,0\rangle$ satisfies (40): it represents the fermionic vacuum.
--
--   Differences from the source:
--   - reading: 'the unique quantum state |ξ⟩ ∈ L which satisfies (40)' → the subspace of such vectors has dimension 1; reason: quantum states are unit vectors up to phase
--   - encoding: Γ = (M, E) connected, unoriented; orientation ε; vertex-wise edge orders → SimpleGraph (Fin m), G.Connected; ε : Fin m → Fin m → ℤ with IsOrientation; rk with IsEdgeOrder (injective ranks on neighbours); reason: every orientation and every linear order of incident edges is of this form
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, Eq. (40) (p. 16)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, Eq. (40) (p. 16).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, Eq. (40)** (p. 16). There is a unique (up to scalars) state `|ξ⟩ ∈ L` with `B̃_k|ξ⟩ = |ξ⟩` for every
`k`; since `B_k = -i c_{2k}c_{2k+1} = 1 - 2a_k†a_k`, `|ξ⟩` represents the fermionic vacuum `|0, …, 0⟩`: for every `J`
of the isomorphism `µ`, `J|0, …, 0⟩` satisfies (40). -/
theorem eq_40_vacuum (m : ℕ) (G : SimpleGraph (Fin m)) (hG : G.Connected) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
    (hε : IsOrientation G ε) (hrk : IsEdgeOrder G rk) :
    Module.finrank ℂ ↥(codeSpace G ε rk ⊓
      (⨅ k : Fin m, LinearMap.ker ((bTilde G k).mulVecLin - LinearMap.id))) = 1 ∧
    (∀ k : Fin m, bOp m k = 1 - (2 : ℂ) • (create m k * annihilate m k)) ∧
    ∀ (J : Matrix (G.edgeSet → Fin 2) (EvenIdx m) ℂ), IsMuMap G ε rk J → ∀ k : Fin m,
      bTilde G k *ᵥ (J *ᵥ Pi.single (⟨fun _ => 0, by simp⟩ : EvenIdx m) 1) =
        J *ᵥ Pi.single (⟨fun _ => 0, by simp⟩ : EvenIdx m) 1 := by sorry

end FermionicQC
