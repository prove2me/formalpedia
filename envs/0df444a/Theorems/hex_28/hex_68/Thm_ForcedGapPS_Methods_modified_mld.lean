-- Prove2me | Theorems.hex_28.hex_68.Thm_ForcedGapPS_Methods_modified_mld
-- name    : ForcedGapPS.Methods.modified_mld
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:38.150249+00:00
-- url     : https://prove2.me/theorems/28680b90-4406-5634-80d8-3d93ef26d408
-- title:
--   Methods, Motivating scenario (PDF 3) — MLD on the modified instance returns a class $\lambda^{*i}$ and the value $\mathbb P_L[\lambda^{*i}]$
-- statement:
--   Let $(H,A,p)$ be a decoding problem, $\sigma\in\mathbb F_2^M$, $\lambda^*$ a most-likely logical class for $\sigma$, $i\in\{1,\dots,K\}$, and $\sigma^{(i)}=(\sigma,1-\lambda^*_i)$. Write $\mathbb P_L^{(i)}$ for the class probabilities of the modified instance $(H^{(i)},A,p,\sigma^{(i)})$. Then:
--
--   1. the MLD value of the modified instance is
--   $$\max_{\lambda}\mathbb P_L^{(i)}[\lambda]=\mathbb P_L[\lambda^{*i}]=\max\{\mathbb P_L[\lambda]:\lambda_i\ne\lambda^*_i\};$$
--   2. if MLD returns a correction $e$ of the modified instance ($H^{(i)}\cdot e=\sigma^{(i)}$) from a most-likely class $\hat\lambda=A\cdot e$ of the modified instance, then $\hat\lambda_i\ne\lambda^*_i$ and $\mathbb P_L[\hat\lambda]=\mathbb P_L[\lambda^{*i}]$, i.e. $\hat\lambda$ is a class $\lambda^{*i}$.
--
--   Differences from the source:
--   - reading: by running MLD on the modified instance we obtain a correction from L^(i) = λ*i → every class λ̂ maximizing the modified class probability and containing a correction e with H^(i)·e = σ^(i), A·e = λ̂ satisfies λ̂_i ≠ λ*_i and P_L[λ̂] = P_L[λ*i]; reason: MLD returns a correction, so the returned class contains one; without that condition the claim fails when every complementary class has probability 0 (then every class maximizes P_L^(i))
--   - reading: λ* = argmax P_L[λ], λ** the second most-likely class, λ*i the most-likely class among those differing from λ* in bit i → λ* any maximizer of P_L (ties allowed); P_L[λ**] := max{P_L[λ] : λ ≠ λ*}, P_L[λ*i] := max{P_L[λ] : λ_i ≠ λ*_i}; reason: the paper uses only the values P_L[λ**], P_L[λ*i]; defining them as maxima makes them independent of tie-breaking
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Motivating scenario, PDF 3 (MLD on the modified instance returns a class λ*i and P_L[λ*i])

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

namespace ForcedGapPS.Methods

/-- Methods, Motivating scenario (arXiv:2605.20346v2, PDF 3). Let `λ*` be a most-likely logical
class for `σ` and `σ^(i) = (σ, 1 - λ*_i)`. Maximum-likelihood decoding on the modified instance
`(H^(i), A, p, σ^(i))` returns the value `P_L[λ*i] = max {P_L[λ] : λ_i ≠ λ*_i}`, and any
correction it returns (a correction `e` with `H^(i)·e = σ^(i)` whose class `A·e` is a most-likely
class of the modified instance) lies in a class `λ̂ = A·e` with `λ̂_i ≠ λ*_i` and
`P_L[λ̂] = P_L[λ*i]`, i.e. in a class `λ*i`. -/
theorem modified_mld {M N K : ℕ} (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
    (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) (i : Fin K) :
    (D.modified i).mldValue (appendBit σ (1 - lstar i)) = D.compValue σ lstar i ∧
      ∀ e : Fin N → ZMod 2,
        (D.modified i).H *ᵥ e = appendBit σ (1 - lstar i) →
        (D.modified i).IsMostLikelyClass (appendBit σ (1 - lstar i)) (D.A *ᵥ e) →
          (D.A *ᵥ e) i ≠ lstar i ∧ D.classProb σ (D.A *ᵥ e) = D.compValue σ lstar i := by sorry

end ForcedGapPS.Methods
