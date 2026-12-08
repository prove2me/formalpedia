-- Prove2me | Theorems.hex_1d.hex_2a.Thm_DepolGaussian_theorem_5
-- name    : DepolGaussian.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:21.949684+00:00
-- url     : https://prove2.me/theorems/1d2a3366-1c7d-5a47-9e96-6fca31f0cb79
-- title:
--   Theorem 5: every typical conditional channel satisfies $\|\Phi^\eta_{M\to N}-\mathcal A_{\frac{1+\eta}{2\eta}}\circ\mathcal L_{\frac{2\eta}{1+\eta}\frac NM}\|_{\diamond,K}\le\varepsilon_{M,K}\to0$
-- statement:
--   Fix $0<\eta<1$ and an excitation cutoff $K$. There are $\varepsilon_{M,K}\to0$ ($M\to\infty$), independent of $N$, such that for every $M\ge K$ every typical sector, $N\le M$, $N\equiv M\pmod2$,
--   $\frac NM\in\big[\eta-\sqrt{2\log M/M},\ \eta+\sqrt{2\log M/M}\big]$, satisfies
--   $$\Big\|\Phi^\eta_{M\to N}-\mathcal A_{\frac{1+\eta}{2\eta}}\circ\mathcal L_{\frac{2\eta}{1+\eta}\frac NM}\Big\|_{\diamond,K}\le\varepsilon_{M,K}.\qquad(16)$$
--
--   Differences from the source:
--   - encoding: Φ^η_{M→N} defined through the Schur–Weyl block of (7) via an unspecified identification Q_{M,N} ≅ Sym^N(C²) → condChannel: Φ^η_{M→N}(X) = (m_{M,N}/p_N) J_N† D_η^{⊗M}(X) J_N with the equivariant copy J_N φ = φ ⊗ |Ψ⁻⟩^{⊗(M−N)/2} of Q_{M,N}; reason: J_N is GL(2)-equivariant (g^{⊗M}J_N = det(g)^{(M−N)/2} J_N S_N(g)), so by Schur's lemma this is the normalized block of (7) for every equivariant identification; Theorem 1 asserts the block decomposition with it
--   - encoding: 'a natural mapping between the Dicke states and the bosonic Fock states has been assumed' (pp. 3-4); cutoff F_K = span{|0⟩,…,|K⟩} → inputs are matrices on Fin (K+1) placed on |D^M_0⟩,…,|D^M_K⟩ (dickeEmbed) or Fock |0⟩,…,|K⟩ (fockEmbed); outputs on Sym^N are read in Fock space by |D^N_j⟩ ↦ |j⟩ (dickeToFock); reason: the paper's identification, used on inputs and outputs alike; the excitation number of |D^n_k⟩ is k
--   - encoding: ‖Φ‖_{⋄,K} = ‖Φ|_{F_K}‖_⋄ (Definition IV.1) → diamondK K Φ = sup over r and X on C^r ⊗ F_K with ‖X‖₁ ≤ 1 of ‖(id ⊗ Φ)(X)‖₁, in [0,∞], unhalved; the output trace norm on C^r ⊗ ℓ²(ℕ) is the sup of the trace norms of finite compressions; reason: the standard diamond norm of the restriction; finite compressions give the trace norm of a trace-class operator; [0,∞] avoids a junk value
--   - reading: η not restricted in the statement (standing η ∈ [0,1], p. 9) → 0 < η < 1; reason: the proof (p. 23 cases 1/2 ≤ η < 1 and 0 < η ≤ 1/2, Lemma IV.5's δ < min{η,1−η}) and G = (1+η)/(2η), 1/(1−η) need 0 < η < 1; η = 0 makes G undefined
--   - reading: window √(2 log M / M) with log unspecified → √(2 · log₂ M / M) (Real.logb 2); reason: the paper's convention 'all logarithms are taken to base 2' (p. 9); the base-2 window is wider than the natural-log one, so the statement implies the natural-log version
--   - encoding: ε_{M,K} (no dependence on N) → ∃ ε : ℕ → ℝ, ε → 0, before ∀ N; reason: the uniformity of (16) over the typical window, as the explicit (IV.32)-(IV.33) show
-- source:
--   arXiv:2609.39747v3, Theorem 5, p. 4

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic

set_option autoImplicit false

open Filter Topology

namespace DepolGaussian

/-- Theorem 5 (arXiv:2609.39747v3, p. 4). Fix `η ∈ (0,1)` and an excitation cutoff `K`. There
are `ε_{M,K} → 0` (`M → ∞`), not depending on `N`, such that for all `M ≥ K` every typical
sector `N` of `M`, `N/M ∈ [η − √(2 log₂ M/M), η + √(2 log₂ M/M)]`, satisfies
`‖Φ^η_{M→N} − A_{(1+η)/(2η)} ∘ L_{(2η/(1+η))(N/M)}‖_{⋄,K} ≤ ε_{M,K}`
(conditional channel in the Dicke basis, read in Fock space via `|D^n_k⟩ ↦ |k⟩`). -/
theorem theorem_5 (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ M N : ℕ, K ≤ M → N ≤ M → N % 2 = M % 2 →
        |(N : ℝ) / M - η| ≤ Real.sqrt (2 * Real.logb 2 M / M) →
        diamondK K (fun X => cutDicke K M N (condChannel η M N) X -
            cutFock K (attOf η ((N : ℝ) / M)) X) ≤ ENNReal.ofReal (ε M) := by sorry

end DepolGaussian
