-- Prove2me | Theorems.hex_2c.hex_ff.Thm_PDPCPolar_lemma_4
-- name    : PDPCPolar.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:03.309279+00:00
-- url     : https://prove2.me/theorems/2cff6bbc-4e7b-5319-8a4b-9b73ce6cbbc9
-- title:
--   Lemma 4: $WU_\Gamma U_\Lambda V$ is implemented by one-way LOCC with $\ell$ pairs and $s_x+s_z+2\ell$ dits; net rate $(k-\ell)\log_2d/m$
-- statement:
--   In the setting of Theorem 1 ($d$ prime, an EACSS code with $H$ invertible, a purification $|\sigma\rangle_{ABE}$, POVM families $\Lambda$ and $\Gamma'$), the quantum operation $WU_\Gamma U_\Lambda V$ can be implemented by consuming $\ell$ entangled pairs and transmitting $s_x+s_z+2\ell$ dits of classical information: the one-way LOCC protocol of the proof (Alice measures $\check A$ in the standard basis and $\hat A$ in the Fourier basis and teleports $\underline A$ using $\ell$ maximally entangled qudit pairs; Bob applies $U_\Lambda$, $U_\Gamma$ and the controlled-$\bar Z$ controlled on the received values and the teleported qudits; Alice applies $F^\dagger$ on $\bar A$) produces on $\bar A\bar R$ exactly the state $\Psi_{\bar A\bar R}$ of $WU_\Gamma U_\Lambda V|\sigma\rangle^{\otimes m}|0\rangle|0\rangle$, and its classical message ranges over $d^{s_z+s_x+2\ell}$ values. The net rate of entanglement distillation is therefore $\frac1m(k-\ell)\log_2d$.
--
--   Differences from the source:
--   - reading: "can be implemented by consuming ℓ entangled pairs and transmitting s_x + s_z + 2ℓ dits" → the explicit protocol of the proof (resource |Φ⟩^{⊗ℓ}, message type of size d^{s_z+s_x+2ℓ}) has the same output on Ā R̄ as W U_Γ U_Λ V; reason: the paper fixes no LOCC formalism; the protocol is the one described in the proof and Figure 1, and Ā R̄ is the output of the scheme
--   - reading: "the net rate is therefore (1/m)(k − ℓ) log₂ d" → netRate C = (k − ℓ) log₂ d / m, a definition; reason: the sentence defines the net rate as pairs produced minus pairs consumed per copy
--   - generalization: registers in contiguous order (first k outputs of V are Ā, next s_z Ǎ, next s_x Â, last ℓ A̲) → any assignment of the m outputs of V to the four registers (EACSSCode.reg); reason: the paper notes (p. 12) that a permutation of the outputs of V puts any register assignment into code order without changing the code; the contiguous assignment is one instance, so the statement specializes to the printed one
--   - reading: W is "the final controlled-Z̄ and F† on each qudit in Ā"; U_Γ "a coherent implementation of Γ" → W = (V on A′^m, controlled phase ω^{r·a′_Ā} from R̄ to Ā′, F† on Ā); U_Γ = Σ_r √Γ(r; ·) ⊗ |r⟩ controlled on the standard basis of Â ∪ A̲ between F† and F (Figure 1); reason: the proof of Theorem 1 (p. 8) realizes the controlled-Z̄ exactly this way and needs W|ψ″₃⟩ = |Φ⟩ ⊗ |ξ⟩; U_Λ is the paper's (22) and U_Γ is the same coherent implementation for Γ
--   - reading: systems B, E (and the ensemble's B, E) of unstated dimension → finite-dimensional systems, given by finite index types with vectors as functions to ℂ and operators as matrices; reason: the paper never states the dimension of B or E, but Secs. 2.1–3 work with finite-dimensional systems throughout (qudits ℂ^d, traces, POVMs, entropies), every application is a PDPC with B, E ≅ ℂ^d, and the bosonic modes of Sec. 2.5 enter only through Lemma 3 after truncation to Fock levels < d
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Lemma 4, p. 9

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS
import Definitions.hex_97.hex_c2.Def_PDPCPolar_LOCC

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Lemma 4, p. 9.
The quantum operation `W U_Γ U_Λ V` can be implemented by consuming `ℓ` entangled pairs and
transmitting `s_x + s_z + 2ℓ` dits of classical information: the explicit one-way LOCC protocol
of the proof (Alice measures `Ǎ` in the standard and `Â` in the Fourier basis and teleports `A̲`
with `ℓ` maximally entangled qudit pairs; Bob applies `U_Λ`, `U_Γ` and the controlled-`Z̄`
controlled on the received values and the teleported qudits) outputs the same state on `Ā R̄` as
`W U_Γ U_Λ V |σ⟩^{⊗m}|0⟩|0⟩`, and its message consists of `s_z + s_x + 2ℓ` dits. The net rate of
entanglement distillation is therefore `(1/m)(k − ℓ) log₂ d`. -/
theorem lemma_4 (d m : ℕ) [Fact d.Prime] {β E : Type} [Fintype β] [DecidableEq β] [Fintype E]
    [DecidableEq E] (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (hΛ : ∀ y, IsPOVM fun z => Λ z y)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y) :
    loccBarR C σ Λ Γ' = margBarR C (Psi C σ Λ Γ') ∧
      Fintype.card C.Msg = d ^ (C.sz + C.sx + 2 * C.ell) ∧
      netRate C = ((C.k : ℝ) - C.ell) * Real.logb 2 d / m := by sorry

end PDPCPolar
