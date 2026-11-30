-- Prove2me | Theorems.hex_45.hex_7b.Thm_IncoherentPurity_Adaptive_Supplement_nonadaptive_transcript_kl
-- name    : IncoherentPurity.Adaptive.Supplement.nonadaptive_transcript_kl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:54.198324+00:00
-- url     : https://prove2.me/theorems/457b2177-77ce-44dd-9ab1-b3f44c694ecc
-- title:
--   Information of a non-adaptive transcript under a mixture
-- statement:
--   **Information of a non-adaptive transcript under a hidden-parameter mixture.**
--
--   Let $\mathcal P$ be a non-adaptive incoherent protocol on $d$-dimensional states. Let $\mu$ be a probability law on a hidden parameter $v$, and let $\rho_0(v),\rho_1(v)$ be two measurable families of states. Draw $v\sim\mu$ once and run $\mathcal P$ for $N$ steps on $\rho_1(v)$ (respectively on $\rho_0(v)$); write $T_1$ and $T_0$ for the resulting mixed transcript laws.
--
--   Suppose there is $B\in[0,\infty]$ such that for every step $i$ and every seed $r$, the $\mu$-averaged single-copy information of the preselected POVM $M_{i,r}$ is at most $B$:
--   $$\int D\bigl(p^{M_{i,r}}_{\rho_1(v)}\,\big\|\,p^{M_{i,r}}_{\rho_0(v)}\bigr)\,d\mu(v)\le B .$$
--   Then
--   $$D(T_1\,\|\,T_0)\le N\,B .$$
--
--   This is the information-accounting step, Equations (5.13)–(5.16), of the proof of Proposition 5.4. It combines convexity of KL divergence over the mixture in $v$ with additivity for outcomes that are conditionally independent given the seed.
-- source:
--   Optimal purity estimation with incoherent measurements (pinned source), proof of Proposition 5.4, Eqs. (5.13)-(5.16), PDF p.17

import Definitions.hex_d2.hex_27.Def_IncoherentPurity_Adaptive_Supplement_Testing

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive.Supplement

/-- Equations (5.13)–(5.16), PDF p.17 (proof of Proposition 5.4): for a non-adaptive protocol,
draw a hidden parameter `v ∼ μ` once and run the protocol on `ρ₁ v`, resp. `ρ₀ v`, for `N` steps.
If, for every step `i` and seed `r`, the `v`-averaged single-copy KL divergence of the
preselected POVM is at most `B`, then the KL divergence between the two transcript laws is at
most `N * B` (log-sum inequality over the mixture in `v`, then additivity of KL for the
conditionally independent outcomes given the seed). -/
theorem nonadaptive_transcript_kl {d : ℕ} (P : Protocol d) (hP : IsNonadaptive P)
    {V : Type*} [MeasurableSpace V] (μ : Measure V) [IsProbabilityMeasure μ]
    (ρ₀ ρ₁ : V → State d) (h₀ : Measurable ρ₀) (h₁ : Measurable ρ₁) (N : ℕ) (B : ℝ≥0∞)
    (hB : ∀ i r, ∫⁻ v, InformationTheory.klDiv
        ((P.measurement i (r, fun _ => Sum.inl ())).born (ρ₁ v))
        ((P.measurement i (r, fun _ => Sum.inl ())).born (ρ₀ v)) ∂μ ≤ B) :
    InformationTheory.klDiv (μ.bind (fun v => transcriptLaw P (ρ₁ v) N))
        (μ.bind (fun v => transcriptLaw P (ρ₀ v) N)) ≤ N * B := by sorry

end IncoherentPurity.Adaptive.Supplement
