-- Prove2me | Theorems.hex_3e.hex_35.Thm_MayersUSQC_lemma_7
-- name    : MayersUSQC.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:01.356457+00:00
-- url     : https://prove2.me/theorems/3e35c371-6d76-5a9d-af3b-b57677b099ec
-- title:
--   Lemma 7 — $\mathcal S\wedge\mathcal X_2^\prime\wedge\mathcal X_3\Rightarrow_{\lambda+\eta+2\sqrt{2\eta}}\mathcal N_\sigma$
-- statement:
--   Let $\delta>0$, $0<p_T\le1$, $\varepsilon>0$ and $\tau>0$ (the parameters of $\mathcal X'_2$), and any $\gamma>0$; let $\lambda=2^{-\tau n_E^{\min}}$, $\eta=2\sqrt\gamma+\gamma$, $\sigma=\eta+\sqrt{2\eta}$. In the modified protocol, for every attack of Eve–Bob and every rule for $F$ and $m$: except with probability $\lambda+\eta+2\sqrt{2\eta}$, if $\mathcal X'_2\wedge\mathcal X_3$ holds and the view $v$ has the small sphere property $\mathcal S$ with radius $d_+(\varepsilon)$ and precision $\gamma$, then $v$ is $\sigma$-informative about the key $k=K\bullet g[E]$:
--   $$\Pr(\mathcal S\wedge\mathcal X'_2\wedge\mathcal X_3\wedge\neg\mathcal N_\sigma)\le\lambda+\eta+2\sqrt{2\eta}.$$
--
--   Differences from the source:
--   - reading: "Except with probability λ + η + 2√(2η), if 𝒳′₂ ∧ 𝒳₃ and 𝒮 then v is σ-informative" → Pr(𝒮 ∧ 𝒳′₂ ∧ 𝒳₃ ∧ ¬𝒩_σ) ≤ λ + η + 2√(2η); reason: the remark on p. 389 restates the lemma as the probabilistic implication 𝒮 ∧ 𝒳′₂ ∧ 𝒳₃ ⇒_{λ+η+2√(2η)} 𝒩_σ
--   - reading: 𝒳′₂: H^{−1}(1 − (r + m)/n_E − τ) n_E ≥ 2d_+(ε) → n_E > 0, 0 ≤ 1 − (r + m)/n_E − τ, and H^{−1}(1 − (r + m)/n_E − τ) n_E ≥ 2d_+(ε); reason: H^{−1} is defined on [0, 1] only and (r + m)/n_E is undefined for n_E = 0; a run outside this domain fails the constraint
--   - generalization: E_{q|c} = |φ_{c,q}⟩⟨φ_{c,q}| of rank one, without loss of generality (p. 377) → E_{(h,j)|c} any positive operators with h-marginal E_{h|b̃}; the sphere properties are stated through E_{q|c} and reduce to Eq. (25) and Definition 5 for φ̃_{c,q} in the rank-one case; reason: it covers every attack of the paper and needs no refinement argument
--   - generalization: r and m depend on d_T; F and K are determined in view of n_E, r and m (pp. 368–370) → F, r and m are arbitrary functions (a CodeRule) of the public data (a, b, R, g[R], 𝒟, h[R]) available before Step 5; reason: every rule of the paper is such a function; the statement holds for all of them
--   - encoding: any realization of the BB84 states (Fig. 1: 0°, 90°, 45°, −45°) → |0⟩, |1⟩, (|0⟩ ± |1⟩)/√2; reason: the paper says the proof is the same for any realization; this is the one of Fig. 1
--   - reading: quantum systems H^A, H^B, H^E (Section 3.3 works with a finite orthonormal basis) → finite-dimensional spaces ℂ^bS, ℂ^e and finite outcome sets J; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
--   - reading: p_T > 0, the probability that a position is tested → 0 < p_T ≤ 1; reason: p_T is a probability
--   - generalization: n_E^min, n_Ω^min and m^max are deterministic functions of all the parameters, linear in the security parameter N (p. 371) → arbitrary natural numbers (fields of Params), for every N; reason: the bound is claimed for every value of these parameters; the paper's choices are particular values
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 7, p. 388

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 7 (p. 388): let `ε > 0` and `τ > 0` be the
parameters of the validation constraint `𝒳′₂`, and consider any `γ > 0`. Let
`λ = 2^{−τ n_E^min}`, `η = 2√γ + γ` and `σ = η + √(2η)`. In the modified protocol, for every
attack of Eve–Bob: except with probability `λ + η + 2√(2η)`, if the constraint `𝒳′₂ ∧ 𝒳₃` holds
and the view `v` has the small sphere property `𝒮` with radius `d_+(ε)` and precision `γ`, then `v`
is `σ`-informative (about the key `k = K • g[E]`); i.e. `𝒮 ∧ 𝒳′₂ ∧ 𝒳₃ ⇒_{λ+η+2√(2η)} 𝒩_σ`. -/
theorem lemma_7 (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (γ : ℝ) (hγ : 0 < γ) :
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let η := 2 * Real.sqrt γ + γ
    let σ := η + Real.sqrt (2 * η)
    probEvent (modLaw P rule A) (fun x =>
        SmallSphere P rule A γ (dPlus P P.ε x.1.1.1.toPub) x.1 ∧ X2' P rule x.1.1.1.toPub ∧
          X3 P rule x.1.1.1.toPub ∧ ¬ IsInformative (modLaw P rule A) σ x) ≤
      lam + η + 2 * Real.sqrt (2 * η) := by sorry

end MayersUSQC
