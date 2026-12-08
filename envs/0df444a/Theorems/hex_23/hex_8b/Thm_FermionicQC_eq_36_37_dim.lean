-- Prove2me | Theorems.hex_23.hex_8b.Thm_FermionicQC_eq_36_37_dim
-- name    : FermionicQC.eq_36_37_dim
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:09.731485+00:00
-- url     : https://prove2.me/theorems/238ba1b4-51e5-5767-b2c5-b5ee016de4cc
-- title:
--   Sec. 8, Eqs. (36)-(37) (p. 15) — Eqs. (36)-(37): consistency of the stabilizers and dim L = 2^{m−1}
-- statement:
--   For a connected graph with $u$ edges: every stabilizer $\tilde C$ of a closed path is Hermitian and of the form $\pm\prod_{(j,k)}\sigma^{\alpha_{jk}}_{jk}$; the stabilizers commute; whenever a product of several stabilizers is a constant $c$, then $c=1$; the group they generate has $2^{u-m+1}$ elements ($u-m+1$ independent stabilizers); and $\dim L=2^{m-1}=\dim H_0$ (37).
--
--   Differences from the source:
--   - encoding: 'the number of independent stabilizer operators equals u − m + 1' → the generated group has 2^{u+1−m} elements; reason: a consistent commuting group of Pauli operators is (ℤ/2)^r with r independent generators; u + 1 − m avoids ℕ truncation (u ≥ m − 1 for a connected graph)
--   - encoding: ± ∏ σ^{α_jk}_{jk} over a set of different qubits → s • pauliOn (pauliOfLabel ∘ α), s = ±1, α : edges → {I, X, Y, Z}; reason: same operators
--   - encoding: Γ = (M, E) connected, unoriented; orientation ε; vertex-wise edge orders → SimpleGraph (Fin m), G.Connected; ε : Fin m → Fin m → ℤ with IsOrientation; rk with IsEdgeOrder (injective ranks on neighbours); reason: every orientation and every linear order of incident edges is of this form
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, Eqs. (36)-(37) (p. 15)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode
import Definitions.hex_32.hex_4a.Def_FermionicQC_MajoranaCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, Eqs. (36)-(37) (p. 15).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, Eqs. (36)-(37)** (p. 15). The stabilizer operators `C̃` of closed paths are Hermitian and of the form
`± ∏ σ^{α_jk}_jk` (a signed Pauli string on the edge qubits); they commute with each other; whenever a product of
several of them is a constant, the constant is `1`; the group they generate has `2^{u-m+1}` elements
(`u - m + 1` independent stabilizers, `u` the number of edges); and `dim L = 2^{m-1} = dim H_0`. -/
theorem eq_36_37_dim (m : ℕ) (G : SimpleGraph (Fin m)) (hG : G.Connected) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
    (hε : IsOrientation G ε) (hrk : IsEdgeOrder G rk) :
    (∀ (v : Fin m) (w : G.Walk v v), (cycleOp G ε rk w)ᴴ = cycleOp G ε rk w ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ α : G.edgeSet → Fin 4,
        cycleOp G ε rk w = s • pauliOn (fun e => pauliOfLabel (α e))) ∧
    (∀ (v : Fin m) (w : G.Walk v v) (v' : Fin m) (w' : G.Walk v' v'),
      cycleOp G ε rk w * cycleOp G ε rk w' = cycleOp G ε rk w' * cycleOp G ε rk w) ∧
    (∀ (l : List (Σ v : Fin m, G.Walk v v)) (c : ℂ),
      (l.map (fun q => cycleOp G ε rk q.2)).prod = c • (1 : EOp G.edgeSet) → c = 1) ∧
    Nat.card (Subgroup.closure
        {U : (EOp G.edgeSet)ˣ | ∃ (v : Fin m) (w : G.Walk v v), (U : EOp G.edgeSet) = cycleOp G ε rk w}) =
      2 ^ (G.edgeFinset.card + 1 - m) ∧
    Module.finrank ℂ (codeSpace G ε rk) = 2 ^ (m - 1) := by sorry

end FermionicQC
