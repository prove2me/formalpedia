-- Prove2me | Theorems.hex_1f.hex_92.Thm_QuditUnruh_cloner_complement_entanglementBreaking
-- name    : QuditUnruh.cloner_complement_entanglementBreaking
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:17.906793+00:00
-- url     : https://prove2.me/theorems/1f92309f-61ae-5c82-a7c7-1c0e346b93c9
-- title:
--   Proof of Theorem 10 — the complement $S_k^{(d)}$ of every $1\to k$ universal qudit cloner is entanglement breaking
-- statement:
--   For every $d\ge2$ and $k\ge1$, the complementary channel $S_k^{(d)}(\rho)=\mathrm{Tr}_B(V_k\rho V_k^\dagger)$ of the $1\to k$ universal qudit cloner (Definition 2) is entanglement breaking: for every finite reference $R$ and every state $\rho_{RA'}$, $(\mathrm{id}_R\otimes S_k^{(d)})(\rho_{RA'})$ is separable. Equivalently, $\mathrm{Cl}^{(d)}_{1\to k}$ is a Hadamard channel.
--
--   Differences from the source:
--   - encoding: entanglement breaking: (N^C ⊗ id)(|ψ⟩⟨ψ|) separable for the maximally entangled |ψ⟩, Eq. (25) → IsHadamard: for every finite reference ℂ^r and every density matrix ρ_{RA}, (id_R ⊗ N^C)(ρ_{RA}) is a countable convex combination of product density matrices; reason: entanglement breaking on the maximally entangled input is equivalent to entanglement breaking on all inputs (standard, [23, 24]); a countable alphabet X is what (25) allows
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Cloner complements entanglement-breaking (proof of Theorem 10, p. 10), p. 10

import Mathlib
import Definitions.hex_44.hex_01.Def_QuditUnruh_Entropy
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, proof of Theorem 10, pp. 9-10: "We now
proceed to showing that `S_k^{(d)}` is entanglement-breaking for all k, that is
`ς_{BE} = (I ⊗ S_k^{(d)})(Φ^+)` is separable. … and therefore the complementary channel for a
1 → k universal qudit cloner is entanglement-breaking for all k."

Formalization: `S_k^{(d)}(ρ) = Tr_B(V_k ρ V_k†)` for the 1 → k cloner isometry of Definition 2;
entanglement breaking means `(id_R ⊗ S_k)(ρ_{RA})` is separable for every finite reference `R`
and every state `ρ_{RA}` (`IsHadamard (clonerV d k)`: the cloner is a Hadamard channel).
-/

namespace QuditUnruh

/-- **The complement of every `1 → k` universal qudit cloner is entanglement breaking** (proof
of Theorem 10, p. 10): for `d ≥ 2` and `k ≥ 1`, `S_k^{(d)}` is entanglement breaking, i.e.
`Cl^{(d)}_{1→k}` is a Hadamard channel. -/
theorem cloner_complement_entanglementBreaking (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    IsHadamard (clonerV d k) := by sorry

end QuditUnruh
