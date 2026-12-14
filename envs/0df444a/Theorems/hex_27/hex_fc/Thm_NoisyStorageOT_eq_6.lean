-- Prove2me | Theorems.hex_27.hex_fc.Thm_NoisyStorageOT_eq_6
-- name    : NoisyStorageOT.eq_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:07.802813+00:00
-- url     : https://prove2.me/theorems/27fccdef-531d-572c-b8a5-e86f07aa1601
-- title:
--   Eq. (6): security of the noise-protected Protocol 2, $\delta_{sec}\le2^{\ell/2-1+h(p_{error})m/4}\Delta_{\max}^{(\log(4/3)/2)m}$
-- statement:
--   This is the paper's simplified setting on the $m\ge1$ remaining qubits (the definition `secStateSyn`). Let $\mathcal F$ be a two-universal class of functions $\{0,1\}^m\to\{0,1\}^\ell$, and let $S=\bigotimes_{i=1}^mS_i$ be an individual-storage attack with $C'$, $\bar C'$ and $\Delta_{\max}$ as in Protocol 1. Let $0\le p_{error}<\tfrac12$. In addition to $\rho_B$, Bob holds the syndromes $D_{\bar C'}=\mathrm{syn}(X|_{I_{\bar C'}})$, an arbitrary function of $\theta$ and $X|_{I_{\bar C'}}$ of $k$ bits with $k\le m\,h(p_{error})/2$, and $D_{C'}$, an arbitrary function of $\theta$ and $X|_{I_{C'}}$. Then
--   $$\delta_{sec}=d(S_{\bar C'}|S_{C'}C',D_+,D_\times,\rho_B)\le2^{\frac\ell2-1+h(p_{error})\frac m4}(\Delta_{\max})^{\frac{\log(4/3)}2m}.$$
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - encoding: super-operators $S_i:\mathbb C^2\to\mathbb C^{k}$ → Kraus-form channels `WildeQIT.QChannel (Fin 2) (Fin k)`; reason: Choi-Kraus theorem: the same set of maps
--   - encoding: Bob's register holds $I_+,I_\times$ and the bit $C'$ → Bob's register holds $\Theta$; the constant $C'$ is omitted; reason: $\Theta$ and $(I_+,I_\times)$ determine each other, and $C'$ is a fixed function of $S$, so conditioning on it changes nothing (Eq. (2))
--   - reading: $\log(4/3)$ → $\log_2(4/3)$; reason: logarithms are base 2 throughout the paper (binary entropy, Lemma 4's proof needs $p^{-\lambda}+p^{1-\lambda}=2$ at $p=1/2$)
--   - encoding: $m$ remaining qubits → $1\le m$; reason: $\Delta_{\max}$ over no qubits is undefined
--   - reading: Protocol 2 with erasures, the abort test and $m_b\approx m/2$ → the paper's simplified setting: Protocol 1's analysis on the $m$ remaining qubits plus the two syndromes; reason: the paper derives (6) only in this setting ("Let us for simplicity assume that $m_b=m/2$ … we restrict ourselves to the set of remaining qubits")
--   - generalization: $\mathrm{syn}(X|_{I_{\bar C'}})$, a linear-code syndrome "which is $m\,h(p_{error})/2$ bits long" → any function of $(\theta,X|_{I_{\bar C'}})$ with $k\le m\,h(p_{error})/2$ bits, and any function of $(\theta,X|_{I_{C'}})$ for the other syndrome; reason: the bound uses only the length of the syndrome (Eq. (3)); the paper's syndrome is the case of a linear code with $k=m\,h(p_{error})/2$
--   - encoding: $p_{error}<1/2$ → $0\le p_{error}<1/2$; reason: $p_{error}$ is a probability
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Eq. (6) (p. 6)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1
import Definitions.hex_81.hex_a0.Def_NoisyStorageOT_Protocol2
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

/-!
# NoisyStorageOT.eq_6

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Eq. (6), security of the noise-protected Protocol 2 (p. 6).

"Then we use the bound in Lemma 1 for each `θ ∈ {+,×}^n` where we now have to condition on the
additional information `syn(X|_{I_{C̄′}})` which is `m h(p_error)/2` bits long. Using Eq. (3) and
following identical steps in the remainder of the proof implies
`δ_sec ≤ 2^{ℓ/2 − 1 + h(p_error) m/4} (Δ_max)^{(log(4/3)/2) m}` (6)."

Stated in the paper's simplified setting (`m_b = m/2`, the `m` remaining qubits, see
`secStateSyn`), for every syndrome length `k ≤ m h(p_error)/2`; `h` is the binary entropy (base 2)
and `0 ≤ p_error < 1/2`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem eq_6 {m ℓ k k' : ℕ} (hm : 1 ≤ m) (𝓕 : Finset (Hash m ℓ)) (h𝓕 : IsTwoUniversal 𝓕)
    {d : Fin m → ℕ} (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (synBar : (Fin m → Basis) → (Fin m → Bool) → (Fin k → Bool))
    (synC : (Fin m → Basis) → (Fin m → Bool) → (Fin k' → Bool))
    (perr : ℝ) (hp0 : 0 ≤ perr) (hp1 : perr < 1 / 2)
    (hk : (k : ℝ) ≤ (m : ℝ) * WildeQIT.binaryEntropy perr / 2) :
    deltaSecSyn 𝓕 S synBar synC ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1 + WildeQIT.binaryEntropy perr * (m : ℝ) / 4) *
        DeltaMax S ^ (Real.logb 2 (4 / 3) / 2 * (m : ℝ)) := by sorry

end NoisyStorageOT
