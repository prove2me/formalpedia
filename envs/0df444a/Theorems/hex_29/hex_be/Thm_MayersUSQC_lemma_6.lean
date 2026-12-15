-- Prove2me | Theorems.hex_29.hex_be.Thm_MayersUSQC_lemma_6
-- name    : MayersUSQC.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:01.20805+00:00
-- url     : https://prove2.me/theorems/29be00f9-319b-55bc-9f00-1be6e257dfa1
-- title:
--   Lemma 6 (corrected: on the event $n_\Omega\ge n_\Omega^{\min}$) — passing the test implies the small sphere property except with probability $\gamma=\mu(\varepsilon,n_\Omega^{\min})^{1/2}$
-- statement:
--   Let $\delta>0$, $0<p_T\le1$, $p_E=1-p_T$, $\varepsilon>0$ and $\gamma=\mu(\varepsilon,n_\Omega^{\min})^{1/2}$ with $\mu$ as in Theorem 1. In the modified protocol, for every attack of Eve–Bob and every rule for $F$ and $m$, $\mathcal P_T\wedge\mathcal X\Rightarrow_\gamma\mathcal S$, where $\mathcal X$ is the event $n_\Omega\ge n_\Omega^{\min}$ and $\mathcal S$ the small sphere property with radius $d''=d_+(\varepsilon)$ and precision $\gamma$:
--   $$\Pr(\mathcal P_T\wedge n_\Omega\ge n_\Omega^{\min}\wedge\neg\mathcal S)\le\gamma.$$
--
--   Differences from the source:
--   - correction: 𝒫_T ⇒_γ 𝒮 → 𝒫_T ∧ (n_Ω ≥ n_Ω^min) ⇒_γ 𝒮; reason: the proof (p. 388) replaces n_Ω by n_Ω^min through Proposition 6, whose conclusion carries the event 𝒳: n ≥ n^min; Theorem 1 uses Lemma 6 under 𝒳₃, which contains n_Ω ≥ n_Ω^min. The printed form is false: an Eve–Bob who lets one position be detected and measures it uninformatively passes 𝒫_T with probability p_E/2 while 𝒮 fails whenever γ < 1/2 (DISPROOF.md). Excluded cases: runs with n_Ω < n_Ω^min
--   - generalization: E_{q|c} = |φ_{c,q}⟩⟨φ_{c,q}| of rank one, without loss of generality (p. 377) → E_{(h,j)|c} any positive operators with h-marginal E_{h|b̃}; the sphere properties are stated through E_{q|c} and reduce to Eq. (25) and Definition 5 for φ̃_{c,q} in the rank-one case; reason: it covers every attack of the paper and needs no refinement argument
--   - generalization: r and m depend on d_T; F and K are determined in view of n_E, r and m (pp. 368–370) → F, r and m are arbitrary functions (a CodeRule) of the public data (a, b, R, g[R], 𝒟, h[R]) available before Step 5; reason: every rule of the paper is such a function; the statement holds for all of them
--   - encoding: any realization of the BB84 states (Fig. 1: 0°, 90°, 45°, −45°) → |0⟩, |1⟩, (|0⟩ ± |1⟩)/√2; reason: the paper says the proof is the same for any realization; this is the one of Fig. 1
--   - reading: quantum systems H^A, H^B, H^E (Section 3.3 works with a finite orthonormal basis) → finite-dimensional spaces ℂ^bS, ℂ^e and finite outcome sets J; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
--   - reading: p_T > 0, the probability that a position is tested → 0 < p_T ≤ 1; reason: p_T is a probability
--   - generalization: n_E^min, n_Ω^min and m^max are deterministic functions of all the parameters, linear in the security parameter N (p. 371) → arbitrary natural numbers (fields of Params), for every N; reason: the bound is claimed for every value of these parameters; the paper's choices are particular values
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 6, p. 385

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 6 (p. 385), corrected (the event
`𝒳: n_Ω ≥ n_Ω^min` added on the left, as introduced by the proof through Proposition 6, p. 388):
let `γ = μ(ε, n_Ω^min)^{1/2}` with `μ` as in Theorem 1. In the modified protocol, for every attack
of Eve–Bob, `𝒫_T ∧ 𝒳 ⇒_γ 𝒮`, where `𝒮` is the small sphere property with radius `d″ = d_+(ε)` and
precision `γ`: `Pr(𝒫_T ∧ n_Ω ≥ n_Ω^min ∧ ¬𝒮) ≤ γ`. -/
theorem lemma_6 (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J] (A : EveBobAttack N rule J) :
    let γ := Real.sqrt (fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin)
    probEvent (modLaw P rule A) (fun x =>
        PT P x.1.1.1.toPub ∧ P.nOmin ≤ x.1.1.1.toPub.nOmega ∧
          ¬ SmallSphere P rule A γ (dPlus P P.ε x.1.1.1.toPub) x.1) ≤ γ := by sorry

end MayersUSQC
