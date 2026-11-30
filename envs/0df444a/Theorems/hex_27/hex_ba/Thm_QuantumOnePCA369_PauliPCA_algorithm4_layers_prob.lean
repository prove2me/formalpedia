-- Prove2me | Theorems.hex_27.hex_ba.Thm_QuantumOnePCA369_PauliPCA_algorithm4_layers_prob
-- name    : QuantumOnePCA369.PauliPCA.algorithm4_layers_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:49:04.165237+00:00
-- url     : https://prove2.me/theorems/27bac8e8-ab8a-5868-a95d-192ae1a69fb9
-- title:
--   All layers of Algorithm 4 estimate accurately
-- statement:
--   There is a constant $C>0$ such that the following holds. Let $n\ge1$, let $\rho$ be an $n$-qubit density matrix, let $k,M\ge1$, $0<p\le\tfrac12$ and $0<\delta_L<1$. Run Algorithm 4 with parameters $k,M,p$, layer confidence $\delta_L$ and any exact eigensolver. Then with probability at least $1-n\delta_L$, every stage $j$ that runs Algorithm 3 (the pruning stages and the final stage) has normalized squared estimation error
--   $$\tau_j\ \le\ \frac{C\,k\,n\,\log\big(k\,2^n/(p\,\delta_L)\big)}{M}.$$
--   Here $\tau_j=\sum_{s}\|\xi_s\|_\infty^2/\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$ over the prefixes $s$ of the layer whose mass is at least the layer threshold $p/2^\ell$.
--
--   This is the probabilistic half of the proof of Lemma 4.3. Each layer's matrices $\tilde U_s$ are determined by the earlier layers, so the statement follows from Lemma 3.7 applied conditionally on the earlier layers and a union bound over the at most $n$ layers.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (pp. 15–17): 'By Lemma 3.7 and conditioning, it holds with probability at least $1-\delta$ that for all $\ell$ ...'

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run

namespace QuantumOnePCA369.PauliPCA

theorem algorithm4_layers_prob :
    ∃ C : ℝ, 0 < C ∧ ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (k M : ℕ) (p δL : ℝ),
      1 ≤ n → IsDensity ρ → 1 ≤ k → 1 ≤ M → 0 < p → p ≤ 1 / 2 → 0 < δL → δL < 1 →
      1 - n * δL ≤ (alg4Proto ch n k M p δL).prob ρ (fun r y =>
        ∀ j : Fin n, (j.val + 1 = n ∨ k < 2 ^ (j.val + 1)) →
          alg4Tau ch n k M p δL r y ρ j.val j.isLt ≤
            C * k * n * Real.log (k * 2 ^ n / (p * δL)) / M) := by sorry

end QuantumOnePCA369.PauliPCA
