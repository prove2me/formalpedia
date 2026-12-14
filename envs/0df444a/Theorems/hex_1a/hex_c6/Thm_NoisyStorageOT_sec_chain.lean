-- Prove2me | Theorems.hex_1a.hex_c6.Thm_NoisyStorageOT_sec_chain
-- name    : NoisyStorageOT.sec_chain
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:49.464575+00:00
-- url     : https://prove2.me/theorems/1ac6838f-5993-51ac-9a2a-0668c0442640
-- title:
--   Sec. II.A: the chain $\delta_{sec}=2^{-n}\sum_\theta d(\cdot|\Theta=\theta,\cdot)\le\cdots=2^{\ell/2-1}\sqrt{2^{-n}\prod_i(1+P_g(X_i|S_i(\sigma_{\bar C'})))}$
-- statement:
--   In Protocol 1, let $\mathcal F$ be a two-universal class of functions $\{0,1\}^n\to\{0,1\}^\ell$ and $S=\bigotimes_iS_i$ an individual-storage attack. Write $p_i=P_g(X_i|S_i(\sigma_{\bar C'}))$ and $I_{\bar C'}=I_{\bar C'}(\theta)$. Then:
--
--   1. $\delta_{sec}=2^{-n}\sum_{\theta\in\{+,\times\}^n}d(S_{\bar C'}|\Theta=\theta,S_{C'}C'\rho_B)$;
--   2. $\delta_{sec}\le2^{\ell/2-1}\cdot2^{-n}\sum_\theta\sqrt{\prod_{i\in I_{\bar C'}}p_i}$;
--   3. $2^{\ell/2-1}\cdot2^{-n}\sum_\theta\sqrt{\prod_{i\in I_{\bar C'}}p_i}\le2^{\ell/2-1}\sqrt{2^{-n}\sum_\theta\prod_{i\in I_{\bar C'}}p_i}$;
--   4. $2^{\ell/2-1}\sqrt{2^{-n}\sum_\theta\prod_{i\in I_{\bar C'}}p_i}=2^{\ell/2-1}\sqrt{2^{-n}\prod_{i=1}^n(1+p_i)}$.
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - encoding: super-operators $S_i:\mathbb C^2\to\mathbb C^{k}$ → Kraus-form channels `WildeQIT.QChannel (Fin 2) (Fin k)`; reason: Choi-Kraus theorem: the same set of maps
--   - encoding: Bob's register holds $I_+,I_\times$ and the bit $C'$ → Bob's register holds $\Theta$; the constant $C'$ is omitted; reason: $\Theta$ and $(I_+,I_\times)$ determine each other, and $C'$ is a fixed function of $S$, so conditioning on it changes nothing (Eq. (2))
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. II.A, non-uniformity chain (p. 4)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1

/-!
# NoisyStorageOT.sec_chain

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. II.A, the non-uniformity chain (p. 4).

"Expressing the non-uniformity in terms of the trace-distance allows us to observe that
`δ_sec = 2^{−n} ∑_{θ∈{+,×}^n} d(S_{C̄′}|Θ = θ, S_{C′} C′ ρ_B)`. … we obtain
`δ_sec ≤ 2^{ℓ/2−1} · 2^{−n} ∑_θ √(∏_{i∈I_{C̄′}} P_g(X_i|S_i(σ_{C̄′})))
≤ 2^{ℓ/2−1} √(2^{−n} ∑_θ ∏_{i∈I_{C̄′}} P_g(X_i|S_i(σ_{C̄′})))
= 2^{ℓ/2−1} √(2^{−n} ∏_{i=1}^n (1 + P_g(X_i|S_i(σ_{C̄′}))))`."

The four steps are stated as one conjunction; `p i = P_g(X_i|S_i(σ_{C̄′}))`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem sec_chain {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) (h𝓕 : IsTwoUniversal 𝓕) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    deltaSec 𝓕 S = (1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis, deltaSecGiven 𝓕 S θ ∧
    deltaSec 𝓕 S ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
      Real.sqrt (∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other)) ∧
    (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
      Real.sqrt (∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other)) ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
        ∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other) ∧
    (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
        ∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other) =
      (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt ((1 / 2 ^ n : ℝ) *
        ∏ i, (1 + PgBasis (S i).apply (choiceC' S).other)) := by sorry

end NoisyStorageOT
