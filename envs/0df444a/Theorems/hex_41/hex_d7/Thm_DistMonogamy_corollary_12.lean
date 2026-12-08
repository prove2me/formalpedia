-- Prove2me | Theorems.hex_41.hex_d7.Thm_DistMonogamy_corollary_12
-- name    : DistMonogamy.corollary_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:40.635572+00:00
-- url     : https://prove2.me/theorems/41d7802b-405b-52ef-8a46-de5a5ad51de4
-- title:
--   Corollary 12: for $x\ge1/2$, erasure and AD channels with noise $>x$ cannot simulate an erasure or AD channel with noise $<x$
-- statement:
--   Let $x\ge1/2$. Arbitrary uses of erasure channels and qubit amplitude-damping (AD) channels with noise parameters (erasure probability, resp. damping) greater than $x$ cannot simulate a single erasure or AD channel with noise parameter less than $x$. Precisely: let the $n$-th resource be $\Phi_n=\bigotimes_{j<m_n}\Phi_{n,j}$ with $m_n\ge1$, where each $\Phi_{n,j}$ is an erasure channel (any input dimension) or a qubit AD channel with noise parameter in $(x,1]$ (number and choice of the channels may depend on $n$), and let the target $\mathcal T$ be an erasure channel with input dimension at least $2$ or a qubit AD channel, with noise parameter in $[0,x)$. Then there are no encoder and decoder channels $\mathcal E_n,\mathcal D_n$ with $\tfrac12\|J_{\mathcal T}-J_{\mathcal D_n\circ\Phi_n\circ\mathcal E_n}\|_1\to0$.
--
--   Differences from the source:
--   - reading: 'arbitrary uses of erasure and AD channels' → the n-th resource is any tensor product of m_n ≥ 1 allowed channels, the number m_n and the channels varying with n; reason: 'arbitrary uses' allows any number and mix of the channels for each n; at least one use, since with zero uses and x > 1 a fully erasing target would be preparable (the statement is vacuous for x > 1 anyway, as no channel has noise in (x, 1])
--   - reading: erasure and AD channels of unspecified input dimension → resource erasure channels of any input dimension; target erasure channel of input dimension ≥ 2; AD channels on a qubit; reason: the AD channel of [23,24] is a qubit channel; a target erasure channel of input dimension 1 is a classical flag channel that a decoder can prepare outright, so the target needs dimension ≥ 2 (the EPR-pair argument of Lemma 8)
--   - reading: qubit AD channel with damping parameter η (no Kraus operators printed) → Kraus operators K₀ = |0⟩⟨0| + √(1−η)|1⟩⟨1|, K₁ = √η|0⟩⟨1|; reason: the standard form of Nielsen–Chuang [23], cited by the paper
--   - encoding: noise parameters greater than x / less than x → resource noise in (x, 1], target noise in [0, x); erasure probability e is the channel N_{1−e}; reason: noise parameters are probabilities; the transmission parametrization of the definitions is λ = 1 − e
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Corollary 12, p. 6

import Mathlib
import Definitions.hex_ea.hex_1e.Def_DistMonogamy_Simulates
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

namespace DistMonogamy

/-- Corollary 12, arXiv:2607.08591v2, p. 6. Let `x ≥ 1/2`. Arbitrary uses of erasure and qubit
amplitude-damping channels with noise parameters (erasure probability, resp. damping) greater
than `x` cannot simulate a single erasure or amplitude-damping channel with noise parameter less
than `x`: for every sequence of resources `Φ_n = ⊗_{j < m_n} Φ_{n,j}` (`m_n ≥ 1` uses, each
`Φ_{n,j}` an erasure channel of any input dimension or a qubit AD channel, with noise in
`(x, 1]`, all varying with `n`) and every target `t` (an erasure channel with input dimension
`≥ 2`, or a qubit AD channel) with noise parameter in `[0, x)`, the `Φ_n` do not simulate `t`. -/
theorem corollary_12 (x : ℝ) (hx : 1 / 2 ≤ x) (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n)
    (r : (n : ℕ) → Fin (m n) → NoisySpec)
    (hr : ∀ n j, x < (r n j).noise ∧ (r n j).noise ≤ 1)
    (t : NoisySpec) (ht : 0 ≤ t.noise ∧ t.noise < x) (htd : t.IsErasure → 2 ≤ t.dim) :
    ¬ SimulatesSeq (X := fun n => (j : Fin (m n)) → (r n j).In)
        (Y := fun n => (j : Fin (m n)) → (r n j).Out)
        (fun n => piKron (fun j => (r n j).channel)) t.channel := by sorry

end DistMonogamy
