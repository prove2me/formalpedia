-- Prove2me | Theorems.hex_10.hex_b4.Thm_SwapSchur_theorem_1
-- name    : SwapSchur.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:55.101754+00:00
-- url     : https://prove2.me/theorems/10b4025f-603a-57d4-ae4d-f2dedcd71813
-- title:
--   Theorem 1: Algorithm 2 performs unitary Schur sampling with at most ⌈6nd² ln(2en/ϵ)⌉ antisymmetric measurements except with probability ϵ
-- statement:
--   Let $n\ge1$, $0<\epsilon<1$, $\lambda\vdash n$ with at most $d$ rows (so $d\ge1$) and $\sigma$ a density matrix supported on the $\lambda$-isotypic component. Run Algorithm 2 with thresholds $R(k)=n(k+1)\ln(2n/\epsilon)$ and $k_{\max}=d$ at the first invocation, and let $T_{\max}=\lceil6nd^2\ln(2en/\epsilon)\rceil$. Then:
--
--   1. the total probability of the transcripts that use more than $T_{\max}$ antisymmetric measurements or whose list $L$ differs from the column lengths $(\lambda'_1,\dots,\lambda'_r)$ of $\lambda$ is at most $\epsilon$; this is $\Pr(\{T>T_{\max}\}\cup F)\le\epsilon$;
--   2. on the transcripts with $L=(\lambda'_1,\dots,\lambda'_r)$, the output, relabelled so that the extracted blocks occupy the column layout of $|\phi_\lambda\rangle$, is the ideal output: the sum of their unnormalized outputs is $p_{\rm succ}\cdot m(n,\lambda)M_\lambda\Pi_\lambda\mathcal T(\sigma)\Pi_\lambda M_\lambda^\dagger$ ($=p_{\rm succ}\,\omega_\lambda\otimes|\eta_\lambda\rangle\langle\eta_\lambda|$), where $p_{\rm succ}$ is their total probability.
--
--   Differences from the source:
--   - reading: F, "the algorithm fails to perform unitary Schur sampling correctly" → F = {L ≠ (λ'_1, …, λ'_r)}, together with clause 2: on the complement of F the relabelled output is p_succ times the λ-block of E_Schur; reason: Sec. IV B (p. 9): the recorded sizes are the column lengths and the extracted state prepares |η_λ⟩, Eq. (18); clause 2 is the second half of "correctly"
--   - reading: an arbitrary input state → an input σ supported on one λ-isotypic component, for every λ; reason: after the initial twirl a general input is a mixture over sectors (Eq. (5)); the probability bound for it follows by linearity, and "correct" refers to the sector
--   - reading: "A contains a single qudit selected from B" → the smallest qudit of B; reason: any fixed choice; the initial uniformly random permutation makes all choices equivalent
--   - encoding: an execution of the protocol → a finite list of transcripts (weight of the classical random choices, product of the operators met, classical record); probabilities are Σ w Re tr(KσK†); qudits 0-based; reason: Lean convention; every classical choice and every outcome is enumerated, so the channel and all probabilities are the paper's
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Theorem 1, p. 9

import Mathlib
import Definitions.hex_da.hex_ef.Def_SwapSchur_Protocols

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Theorem 1**, arXiv:2610.02103v1, p. 9. For every `0 < ϵ < 1`, Algorithm 2 (Sec. IV B; Step 0
twirl, thresholds `R(k) = n(k + 1) ln(2n/ϵ)`, `kmax = d` at the first invocation) satisfies
`Pr({T > T_max} ∪ F) ≤ ϵ`, `T_max = ⌈6nd² ln(2en/ϵ)⌉`, where `T` is the number of antisymmetric
measurements and `F` the event that the algorithm fails to perform unitary Schur sampling
correctly. Stated for every input `σ` supported on a `λ`-isotypic component (`λ ⊢ n`, at most `d`
rows; general inputs are mixtures of such after the twirl), in two clauses:
(i) the total probability of the transcripts with `T > T_max` or with recorded list `L` different
from the column lengths `(λ'_1, …, λ'_r)` of `λ` is at most `ϵ`;
(ii) on the transcripts with `L = (λ'_1, …, λ'_r)` the relabelled output (blocks in the column
layout of `|ϕ_λ⟩`) is the ideal unitary Schur sampling output: their summed unnormalized output is
`p_succ · ω_λ ⊗ |η_λ⟩⟨η_λ|`, i.e. `p_succ` times the `λ`-block `m(n,λ) M_λ Π_λ T(σ) Π_λ M_λ†` of
`E_Schur(σ)`, where `p_succ` is their total probability. -/
theorem theorem_1 {n d : ℕ} (hn : 1 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : Partition d n) (σ : Op n d) (hσ : IsDensity σ)
    (hlam : isotypicProjector lam * σ * isotypicProjector lam = σ) :
    let Tmax : ℕ := ⌈6 * (n : ℝ) * (d : ℝ) ^ 2 * Real.log (2 * Real.exp 1 * n / ε)⌉₊
    let runs := alg2 n d ε
    let good := runs.filter fun b => decide (b.st.L = colList lam.val)
    ((runs.filter fun b => decide (Tmax < b.st.calls ∨ b.st.L ≠ colList lam.val)).map
        fun b => b.w * (b.K * σ * b.Kᴴ).trace.re).sum ≤ ε ∧
    (good.map fun b => (b.w : ℂ) • (b.out * σ * b.outᴴ)).sum =
      (((good.map fun b => b.w * (b.K * σ * b.Kᴴ).trace.re).sum : ℝ) : ℂ) •
        eSchurBlock lam σ := by sorry

end SwapSchur
