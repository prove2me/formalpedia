-- Prove2me | Theorems.hex_05.hex_82.Thm_SublinearPauli_Fidelity_biased_norm_expansion
-- name    : SublinearPauli.Fidelity.biased_norm_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:54.189984+00:00
-- url     : https://prove2.me/theorems/05823279-5eed-59c8-8963-7a992758f8ce
-- title:
--   Expansion of the σ-biased Pauli norm over compatible pairs
-- statement:
--   For $2^N\times 2^N$ complex matrices $\sigma,O$, the $\sigma$-biased Pauli norm
--   $$N_\sigma(O)=\sum_{B\in\{X,Y,Z\}^N}\sum_{x}\operatorname{Re}\operatorname{Tr}(\sigma M_x^B)\,s_O(B,x)^2$$
--   equals
--
--   $$N_\sigma(O)=\frac1{\sqrt d}\sum_{(Q,Q')\in\mathcal S}\frac{\hat O(Q)\,\hat O(Q')\,\hat\sigma(Q\Delta Q')}{3^{N-w(Q\cap Q')}},$$
--
--   where $\mathcal S$ is the set of compatible pairs of Pauli words (at each qubit the letters agree or one is $I$), $Q\Delta Q'$ and $Q\cap Q'$ are the symmetric difference and intersection of compatible words, and $w$ is the Pauli weight.
--
--   This is the identity from which Lemma 2 follows by Hölder's inequality: it rewrites the second moment of P1 as a weighted sum over edges of the random Pauli graph.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, proof of Lemma 2, p.13 (displays before Hölder's inequality)

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Expansion of the σ-biased Pauli norm over compatible pairs (proof of Lemma 2, p.13):
`N_σ(O) = (1/√d) Σ_{(Q,Q') ∈ 𝒮} Ô(Q) Ô(Q') σ̂(Q Δ Q') / 3^{N − w(Q ∩ Q')}`. -/
theorem biased_norm_expansion {N : ℕ} (σ O : Op N) :
    biasedNorm σ O = (1 / Real.sqrt ((2 : ℝ) ^ N)) *
      ∑ Q : PauliString N, ∑ Q' : PauliString N,
        if Compatible Q Q' then
          coeff O Q * coeff O Q' * coeff σ (symmDiff Q Q') / (3 : ℝ) ^ (N - weight (inter Q Q'))
        else 0 := by sorry

end SublinearPauli.Fidelity
