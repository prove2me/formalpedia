-- Prove2me | Theorems.hex_3e.hex_61.Thm_DepolGaussian_lemma_IV_3
-- name    : DepolGaussian.lemma_IV_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:20.008804+00:00
-- url     : https://prove2.me/theorems/3e61b28d-7ade-5ab9-aead-6cbfd5266bc5
-- title:
--   Lemma IV.3: $\|L_{M\to s}-\mathcal L_T\|_{\diamond,K}\le2\sqrt{\frac{\tilde K(\tilde K-1)}{2(M-1)(M-\tilde K+1)}+\frac{\tilde K}{T(1-T)}(\frac sM-T)^2}$ for some $\tilde K\le K$
-- statement:
--   Let $s\le M$, $K\le M-s$ and $0<T<1$. For some $0\le\tilde K\le K$,
--   $$\|L_{M\to s}-\mathcal L_T\|_{\diamond,K}\le2\sqrt{\frac{\tilde K(\tilde K-1)}{2(M-1)(M-\tilde K+1)}+\frac{\tilde K}{T(1-T)}\Big(\frac sM-T\Big)^2},$$
--   where $L_{M\to s}$ is read on inputs in $F_K\subseteq\mathrm{Sym}^M(\mathbb C^2)$ with output in Fock space (Dicke–Fock identification).
--
--   Differences from the source:
--   - encoding: 'a natural mapping between the Dicke states and the bosonic Fock states has been assumed' (pp. 3-4); cutoff F_K = span{|0⟩,…,|K⟩} → inputs are matrices on Fin (K+1) placed on |D^M_0⟩,…,|D^M_K⟩ (dickeEmbed) or Fock |0⟩,…,|K⟩ (fockEmbed); outputs on Sym^N are read in Fock space by |D^N_j⟩ ↦ |j⟩ (dickeToFock); reason: the paper's identification, used on inputs and outputs alike; the excitation number of |D^n_k⟩ is k
--   - encoding: ‖Φ‖_{⋄,K} = ‖Φ|_{F_K}‖_⋄ (Definition IV.1) → diamondK K Φ = sup over r and X on C^r ⊗ F_K with ‖X‖₁ ≤ 1 of ‖(id ⊗ Φ)(X)‖₁, in [0,∞], unhalved; the output trace norm on C^r ⊗ ℓ²(ℕ) is the sup of the trace norms of finite compressions; reason: the standard diamond norm of the restriction; finite compressions give the trace norm of a trace-class operator; [0,∞] avoids a junk value
--   - reading: T unrestricted beyond the channel range 0 ≤ T ≤ 1 → 0 < T < 1; reason: the bound has 1/(T(1−T)); in its use T = 2ηq/(1+η) ∈ (0,1)
--   - encoding: first term K̃(K̃−1)/(2(M−1)(M−K̃+1)) at M = 1 (0/0, K̃ ≤ 1) → Lean division x/0 = 0; reason: the numerator K̃(K̃−1) is 0 there, so 0 is the intended value
-- source:
--   arXiv:2609.39747v3, Lemma IV.3, p. 18

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic

set_option autoImplicit false

namespace DepolGaussian

/-- Lemma IV.3 (arXiv:2609.39747v3, p. 18). For `s ≤ M`, a cutoff `K ≤ M − s` and a
transmissivity `0 < T < 1`, the qubit loss channel `L_{M→s}` (Dicke basis, read in Fock space via
`|D^n_k⟩ ↦ |k⟩`) and the bosonic pure-loss channel `L_T` satisfy, for some `0 ≤ K̃ ≤ K`,
`‖L_{M→s} − L_T‖_{⋄,K} ≤ 2 √( K̃(K̃−1)/(2(M−1)(M−K̃+1)) + (K̃/(T(1−T))) (s/M − T)² )`. -/
theorem lemma_IV_3 (M s K : ℕ) (hsM : s ≤ M) (hK : K ≤ M - s) (T : ℝ) (hT0 : 0 < T)
    (hT1 : T < 1) :
    ∃ K' : ℕ, K' ≤ K ∧
      diamondK K (fun X => cutDicke K M s (loss M s) X - cutFock K (pureLoss T) X) ≤
        ENNReal.ofReal (2 * Real.sqrt (
          (K' : ℝ) * ((K' : ℝ) - 1) / (2 * ((M : ℝ) - 1) * ((M : ℝ) - K' + 1)) +
            (K' : ℝ) / (T * (1 - T)) * ((s : ℝ) / M - T) ^ 2)) := by sorry

end DepolGaussian
